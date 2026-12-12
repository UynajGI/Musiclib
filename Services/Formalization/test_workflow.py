import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import replay
import workflow


HERE = Path(__file__).resolve().parent
EXAMPLE = HERE / "examples" / "tetrachords"


def save(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False), encoding="utf-8")


class ExchangeTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=HERE)
        self.addCleanup(temp.cleanup)
        self.tmp = Path(temp.name)
        self.case = self.tmp / "case"
        shutil.copytree(EXAMPLE, self.case)
        self.response = self.case / "candidate.json"
        self.script = HERE / "workflow.py"

    def cli(self, action, *args, code=0):
        run = subprocess.run([sys.executable, str(self.script), action, str(self.case),
                              *map(str, args)], cwd=self.tmp, encoding="utf-8", capture_output=True)
        self.assertEqual(run.returncode, code, run.stderr + run.stdout)
        return json.loads(run.stdout) if run.stdout else run.stderr

    def test_bundled_candidates_and_review_bindings(self):
        examples = HERE / "examples"
        self.assertCountEqual(replay.CASES, [p.parent.name for p in examples.glob("*/source.json")])
        for name in replay.CASES:
            with self.subTest(name=name):
                folder = examples / name
                case = workflow.read_case(folder)
                candidate, _ = workflow.read_candidate(folder / "candidate.json", case)
                template = workflow.review_template(case, candidate)
                record = workflow.review_status(folder / "review.json", template)
                if record["status"] == "pending":
                    self.assertEqual(record, template)
                self.assertEqual(case["source"]["environment"],
                                 "toolchain" if name == "tetrachords" else "lake")

    def test_register_distinguishes_source_claim_and_target(self):
        old = replay.entry('tetrachords', self.case)
        self.assertFalse(old['stale'])
        path = self.case / 'source.json'
        for field, changed in [('locator', 'source'), ('claim', 'claim')]:
            with self.subTest(field=field):
                save(path, {**old['source'], field: old['source'][field] + ' (revision)'})
                record = replay.entry('tetrachords', self.case)
                self.assertTrue(record['stale'])
                self.assertEqual({k for k in record['fingerprints']
                                  if old['fingerprints'][k] != record['fingerprints'][k]}, {changed, 'subject'})
        save(path, old['source'])
        (self.case / 'Target.lean').write_text(old['target'].replace('k = 6 then 2', 'k = 6 then 1'),
                                               encoding='utf-8')
        record = replay.entry('tetrachords', self.case)
        self.assertTrue(record['stale'])
        self.assertEqual({k for k in record['fingerprints']
                          if old['fingerprints'][k] != record['fingerprints'][k]}, {'target', 'subject'})

    def test_register_scope_and_invalid_review(self):
        current = replay.entry('tetrachords', self.case)
        for key in ('hypothesis', 'formula', 'related', 'declaration', 'quantifiers', 'scope'):
            incomplete = {k: v for k, v in current.items() if k != key}
            self.assertEqual(replay.changes(incomplete, current), (['scope'], []))
            prior = {**current, key: current[key] + ' v2'}
            self.assertEqual(replay.changes(prior, current), (['scope'], []))
            prior['fingerprints'] = {**prior['fingerprints'], 'scope': replay.scope_digest(prior)}
            self.assertEqual(replay.changes(prior, current), (['scope'], []))
        review = self.case / 'review.json'
        save(review, {**workflow.load_json(review), 'status': 'accepted'})
        with self.assertRaises(ValueError):
            replay.entry('tetrachords', self.case)

    def test_exported_fields_and_indexed_page(self):
        self.assertCountEqual(replay.CASES, replay.REFERENCES)
        current = replay.entry('tetrachords', self.case)
        ref = current['reference']
        self.assertIsNone(ref['sha256'])
        self.assertEqual([r['printed'] for r in ref['pages']], [83, 84])
        self.assertEqual(ref['sciverse']['page_no'], 3)
        self.assertNotIn('pdf', ref['pages'][1])
        prior = {**current, 'reference': {**ref, 'sciverse': {**ref['sciverse'], 'textOffset': 0}}}
        self.assertEqual(replay.changes(prior, current), (['reference'], []))
        for key in ('target', 'subject'):
            self.assertEqual(replay.changes({**current, key: ''}, current), ([key], []))
        for key, category in [('locator', 'source'), ('claim', 'claim')]:
            prior = {**current, 'source': {**current['source'], key: ''}}
            self.assertEqual(replay.changes(prior, current), ([category], []))

    def test_reference_page_change(self):
        current = replay.entry('comma', replay.directory('comma'))
        self.assertEqual(current['reference']['pages'][0]['printed'], 26)
        prior = {**current, 'reference': {**current['reference'], 'pages': []}}
        self.assertEqual(replay.changes(prior, current), (['reference'], []))
        self.assertEqual(replay.changes(current, current), ([], []))

    def test_edition_locators_and_correction(self):
        for name, pages in [('sethares', [(1, 1218), (2, 1219)]),
                            ('gis', [(5, 5), (6, 6)]), ('higgs', [(6, 48), (7, 49)])]:
            with self.subTest(name=name):
                current = replay.entry(name, replay.directory(name))
                ref = current['reference']
                self.assertEqual([(p['pdf'], p['printed']) for p in ref['pages']], pages)
                self.assertRegex(ref['sha256'], r'^[0-9a-f]{64}$')
                self.assertEqual(replay.changes(current, current), ([], []))
                self.assertEqual(current['review'], 'pending')
                if name == 'higgs':
                    self.assertIn('p. 48', current['source']['locator'])
                    self.assertIn('49', ref['correction'])
                    self.assertIn('4th below', ref['comparison'])
                    prior = {**current, 'reference': {**ref, 'correction': ''}}
                    self.assertEqual(replay.changes(prior, current), (['reference'], []))

    def test_incomplete_review_rejected(self):
        template = self.cli("review-template", self.response)
        review = self.tmp / "review.json"
        for change in ({"reviewer": "test fixture"}, {"status": "accepted"}, {"date": "2000-01-01"}):
            with self.subTest(change=change):
                save(review, {**template, **change})
                with self.assertRaises(ValueError):
                    workflow.review_status(review, template)

    def test_example_file_exchange_and_pending_review(self):
        prompt = self.tmp / "request.json"
        self.cli("prepare", "-o", prompt)
        packet = workflow.load_json(prompt)
        response = workflow.load_json(self.response)
        self.assertEqual(packet["response_shape"]["case_sha256"], response["case_sha256"])
        self.assertIn("Figure 1", packet["source"]["locator"])
        review = self.tmp / "review.json"
        self.cli("review-template", self.response, "-o", review)
        report = self.cli("check", self.response, "--review", review)
        self.assertEqual(report["kernel"]["status"], "verified")
        self.assertEqual(report["kernel"]["forbidden"], [])
        self.assertEqual(report["semantic_review"]["status"], "pending")

    def test_wrong_interval_vector_fails_in_lean(self):
        target = self.case / "Target.lean"
        target.write_text(target.read_text(encoding="utf-8").replace("k = 6 then 2", "k = 6 then 1"),
                          encoding="utf-8")
        response = workflow.load_json(self.response)
        response["case_sha256"] = self.cli("prepare")["response_shape"]["case_sha256"]
        save(self.response, response)
        report = self.cli("check", self.response, code=1)
        self.assertEqual(report["kernel"]["status"], "rejected")
        self.assertEqual(report["semantic_review"]["status"], "pending")

    def test_candidate_cannot_submit_commands_or_review(self):
        response = workflow.load_json(self.response)
        for override in ({"proof": ["rfl\n#eval 0"]}, {"proof": ["native_decide"]},
                         {"semantic_review": {"status": "accepted"}}, {"case_sha256": "old"}):
            with self.subTest(override=override):
                save(self.response, {**response, **override})
                self.cli("check", self.response, code=2)

    def test_excerpt_limit(self):
        path = self.case / "source.json"
        source = workflow.load_json(path)
        save(path, {**source, "excerpt": "x" * 321})
        self.assertIn("excerpt", self.cli("prepare", code=2))

    def test_semantic_rejection_and_stale_record(self):
        record = self.cli("review-template", self.response)
        review = self.tmp / "review.json"
        save(review, {**record, "status": "rejected", "reviewer": "test fixture",
                      "date": "2000-01-01", "rationale": "Synthetic review to test independence."})
        report = self.cli("check", self.response, "--review", review)
        self.assertEqual(report["kernel"]["status"], "verified")
        self.assertEqual(report["semantic_review"]["status"], "rejected")
        response = workflow.load_json(self.response)
        save(self.response, {**response, "translation_notes": "A revised interpretation."})
        report = self.cli("check", self.response, "--review", review, code=2)
        self.assertEqual(report["kernel"]["status"], "verified")
        self.assertEqual(report["semantic_review"]["status"], "invalid")

    def test_imported_theorems_are_audited_transitively(self):
        # 先编译用于测试的依赖，导入它时不会再次出现旧的 sorry 警告。
        # 公理检查仍须查出这两份候选证明间接依赖的公理。
        root = self.tmp / "fixture"
        root.mkdir()
        shutil.copy(workflow.ROOT / "lean-toolchain", root)
        (root / "lakefile.toml").write_text('name = "fixture"\n[[lean_lib]]\nname = "Helper"\n',
                                            encoding="utf-8")
        (root / "Helper.lean").write_text("""namespace Helper
axiom extra : True
theorem admitted : True := by sorry
theorem usesAdmitted : True := admitted
theorem usesExtra : True := extra
theorem clean : True := True.intro
end Helper
""", encoding="utf-8")
        pin = (root / "lean-toolchain").read_text().strip()
        build = subprocess.run(["elan", "run", pin, "lake", "build", "Helper"], cwd=root,
                               encoding="utf-8", capture_output=True, timeout=120)
        self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
        source_path = self.case / "source.json"
        save(source_path, {**workflow.load_json(source_path), "environment": "lake"})
        (self.case / "Target.lean").write_text("import Lean\nimport Helper\nabbrev PaperClaim := True\n",
                                              encoding="utf-8")
        script_dir = root / "Services" / "Formalization"
        script_dir.mkdir(parents=True)
        self.script = shutil.copy(self.script, script_dir)
        response = workflow.load_json(self.response)
        response["case_sha256"] = self.cli("prepare")["response_shape"]["case_sha256"]
        for name, forbidden in (("clean", []), ("usesExtra", ["Helper.extra"]),
                                ("usesAdmitted", ["sorryAx"])):
            with self.subTest(name=name):
                save(self.response, {**response, "proof": ["exact Helper." + name]})
                result = self.cli("check", self.response, code=int(bool(forbidden)))["kernel"]
                self.assertEqual(result["forbidden"], forbidden, result)
                self.assertEqual(result["status"], "rejected" if forbidden else "verified", result)


if __name__ == "__main__":
    unittest.main()
