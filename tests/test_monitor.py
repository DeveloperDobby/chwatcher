"""Offline regression tests: no storefront, Discord or GitHub requests."""
import copy
import json
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import patch
from types import SimpleNamespace

import monitor as m

BASE = 'https://www.chromehearts.com'
PID = '162006CRYXXX271'
PDP = f'{BASE}/scents/sample/{PID}.html'

def variant_url(size):
    return f'{BASE}/Product-Variation?dwvar_{PID}_size={size}&pid={PID}'


def variant_row(url, status='available'):
    return {'pid': PID, 'master_pid': PID, 'title': 'Sample', 'color': '', 'size': 'M',
            'options': {'size': 'M'}, 'status': status, 'quantity': None,
            'quantity_kind': 'undisclosed', 'quantity_source': '', 'locale': 'en_US',
            'url': PDP, 'lookup_url': url}


def target(**kwargs):
    return dict(pid=PID, url=PDP, title='Sample', variants={}, sources={'core': True},
                options={}, baseline_complete=False, notify_initial=False, **kwargs)


class RegressionTests(unittest.TestCase):
    def setUp(self):
        m._SITE_BLOCKED_UNTIL.clear()
        m._LIVE_HEALTH.clear()
        self.addCleanup(m._SITE_BLOCKED_UNTIL.clear)
        self.addCleanup(m._LIVE_HEALTH.clear)

    def test_cycle_uses_actual_requests_and_preserves_spacing(self):
        now = [0.0]
        def sleep(seconds):
            now[0] += seconds
        with patch.dict(m.os.environ, {'SITE_REQUESTS_PER_MINUTE': '40'}):
            traffic = m.SiteTraffic(45, clock=lambda: now[0], sleep=sleep)
        traffic.samples.extend([4.0] * 8)
        self.assertEqual(traffic.gap, 5)
        self.assertEqual(traffic.cycle_interval, 45)
        self.assertEqual(traffic.admit(PDP), 0)
        self.assertEqual(traffic.admit(PDP), 5)
        traffic.count = 20
        self.assertEqual(traffic.cycle_interval, 100)
        traffic.recovery = {'factor': 8, 'until': time.time() + 100}
        self.assertEqual(traffic.gap, 12)
        self.assertEqual(traffic.admit(PDP), 17)

    def test_block_applies_to_both_host_aliases(self):
        m._SITE_BLOCKED_UNTIL['chromehearts.com'] = time.monotonic() + 100
        traffic = m.SiteTraffic()
        for url in (PDP, PDP.replace('www.', '')):
            with self.assertRaises(m.SiteAccessDenied):
                traffic.admit(url)
        self.assertEqual(traffic.count, 0)

    def test_partial_scan_resumes_without_pdp_and_finishes(self):
        urls = [variant_url(x) for x in ('S', 'M', 'L')]
        initial = target()
        calls = []
        def get(session, url, budget, **kwargs):
            calls.append(url)
            budget[0] -= 1
            return SimpleNamespace(url=url, status_code=200, text='<h1>Sample</h1>', json=lambda: {})
        with patch.object(m, '_detail_get', side_effect=get), \
             patch.object(m, '_variation_seeds', return_value=urls), \
             patch.object(m, '_parse_variant', side_effect=lambda data, url, t: (variant_row(url), [])):
            first, _ = m.check_product_variants(None, initial, [3])
            self.assertEqual(calls, [PDP, *urls[:2]])
            self.assertEqual(first['scan_queue'], urls[2:])
            self.assertFalse(first['baseline_complete'])
            second, _ = m.check_product_variants(None, first, [1])
            self.assertEqual(calls, [PDP, *urls])
            self.assertTrue(second['baseline_complete'])
            self.assertEqual(second['scan_queue'], [])
            self.assertIn('last_full_scan_at', second)
            self.assertEqual(initial['variants'], {})

    def test_partial_last_slice_without_row_preserves_prior_observation(self):
        url = variant_url('L')
        initial = target(scan_queue=[url], scan_seen=[variant_url('M')], scan_observed=1,
                         last_pdp_checked_at=m._when())
        def get(session, url, budget, **kwargs):
            budget[0] -= 1
            return SimpleNamespace(json=lambda: {})
        with patch.object(m, '_detail_get', side_effect=get) as getter, \
             patch.object(m, '_parse_variant', return_value=(None, [])):
            current, events = m.check_product_variants(None, initial, [1])
        self.assertEqual(getter.call_args.args[1], url)
        self.assertTrue(current['baseline_complete'])
        self.assertEqual(events, [])

    def test_expired_cache_refreshes_pdp(self):
        url = variant_url('M')
        initial = target(last_pdp_checked_at='2000-01-01T00:00:00+00:00')
        initial['variants']['old'] = variant_row(url)
        def get(session, url, budget, **kwargs):
            budget[0] -= 1
            return SimpleNamespace(url=url, status_code=200, text='<h1>Sample</h1>', json=lambda: {})
        with patch.object(m, '_detail_get', side_effect=get) as getter, \
             patch.object(m, '_variation_seeds', return_value=[url]), \
             patch.object(m, '_parse_variant', return_value=(variant_row(url), [])):
            current, _ = m.check_product_variants(None, initial, [2])
        self.assertEqual([c.args[1] for c in getter.call_args_list], [PDP, url])
        self.assertTrue(current['baseline_complete'])

    def test_single_request_no_option_product(self):
        initial = target()
        response = SimpleNamespace(url=PDP, status_code=200, text='<h1>Sample</h1>')
        with patch.object(m, '_detail_get', return_value=response), \
             patch.object(m, 'detect_availability', return_value={'title': 'Sample', 'status': 'available'}):
            current, events = m.check_product_variants(None, initial, [1])
        self.assertTrue(current['baseline_complete'])
        self.assertEqual(events, [])

    def test_restock_notification_and_initial_baseline(self):
        initial = target()
        url = variant_url('M')
        self.assertEqual(m._merge_variant(initial, variant_row(url, 'sold_out')), [])
        events = m._merge_variant(initial, variant_row(url, 'available'))
        self.assertEqual(len(events), 1)
        self.assertEqual(events[0]['previous_status'], 'sold_out')
        self.assertEqual(m._merge_variant(initial, variant_row(url, 'available')), [])

    def test_catalog_detail_background_order(self):
        core = {'id': 'core', 'name': 'Core', 'url': BASE+'/scents', 'mode': 'catalog', 'enabled': True}
        optional = {'id': 'optional', 'name': 'Optional', 'url': BASE+'/optional', 'mode': 'catalog',
                    'optional_catalog': True, 'enabled': True}
        calls = []
        def fetch(mon, browser):
            calls.append(mon['id'])
            return ''
        def detail(session, t, budget):
            calls.append('detail')
            budget[0] -= 1
            return copy.deepcopy(t), []
        with tempfile.TemporaryDirectory() as folder:
            config = Path(folder)/'config.json'
            state = Path(folder)/'state.json'
            config.write_text(json.dumps({'monitors': [core, optional]}))
            m.save_state(state, {'version': m.STATE_VERSION, 'monitors': {}, 'tracked_products': {'product': target()}})
            with patch.object(m, 'fetch_html', side_effect=fetch), \
                 patch.object(m, 'compare', return_value=({'seen': {}}, [])), \
                 patch.object(m, 'check_product_variants', side_effect=detail):
                self.assertEqual(m.run(config, state, dry_run=True), 0)
        self.assertEqual(calls, ['core', 'detail', 'optional'])


if __name__ == '__main__':
    unittest.main()
