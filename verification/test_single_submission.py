"""Regression checks for accidental split submissions or lost public results."""
import importlib.util
import json
import pathlib
import shutil
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
SPEC = importlib.util.spec_from_file_location("single_submission", ROOT / "scripts/audit-single-submission.py")
AUDIT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(AUDIT)


class SubmissionLayoutTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = pathlib.Path(self.directory.name)
        for filename in ("comparator.json", "PermutohedronChallenge.lean"):
            shutil.copy2(ROOT / filename, self.root / filename)
        archive = self.root / "verification/legacy-split-statements"
        archive.mkdir(parents=True)
        for path in (ROOT / "verification/legacy-split-statements").glob("*.json.snapshot"):
            shutil.copy2(path, archive / path.name)

    def write_config(self, transform):
        path = self.root / "comparator.json"
        config = json.loads(path.read_text())
        transform(config)
        path.write_text(json.dumps(config))

    def test_complete_consolidated_entry(self):
        AUDIT.check(self.root)

    def test_loss_of_a_monodromy_result_is_rejected(self):
        self.write_config(lambda config: config["theorem_names"].remove(
            "PermutohedronCover.meridian_root_path_lifting_is_transposition"))
        with self.assertRaisesRegex(ValueError, "18 original declarations"):
            AUDIT.check(self.root)

    def test_additional_nested_configuration_is_rejected(self):
        other = self.root / "historical"
        other.mkdir()
        shutil.copy2(self.root / "comparator.json", other / "old-check.json")
        with self.assertRaisesRegex(ValueError, "expected only comparator.json"):
            AUDIT.check(self.root)

    def test_legacy_challenge_import_is_rejected(self):
        path = self.root / "PermutohedronChallenge.lean"
        path.write_text(path.read_text().replace("import Mathlib", "import ChallengeMonodromy", 1))
        with self.assertRaisesRegex(ValueError, "import only Mathlib"):
            AUDIT.check(self.root)

    def test_replacing_fixed_objects_with_definition_holes_is_rejected(self):
        self.write_config(lambda config: config.update(definition_names=["PermutohedronCover.vertexSet"]))
        with self.assertRaisesRegex(ValueError, "no definition holes"):
            AUDIT.check(self.root)

    def test_duplicate_target_cannot_replace_an_omitted_target(self):
        self.write_config(lambda config: config["theorem_names"].__setitem__(0, config["theorem_names"][1]))
        with self.assertRaisesRegex(ValueError, "18 original declarations"):
            AUDIT.check(self.root)


if __name__ == "__main__":
    unittest.main()
