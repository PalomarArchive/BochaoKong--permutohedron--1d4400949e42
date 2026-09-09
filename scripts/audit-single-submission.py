#!/usr/bin/env python3
"""Check that one independent Challenge and one config retain all 18 audited results.

This checks submission organization and declaration coverage, not Lean expression
equality or proof validity. Those require the statement audit and Comparator.
"""
import argparse
import json
import pathlib
import re
import sys


def check(root: pathlib.Path) -> None:
    configs = []
    for path in root.rglob("*.json"):
        relative = path.relative_to(root)
        if any(part.startswith(".") for part in relative.parts):
            continue
        if relative.parts[:2] == ("verification", "runs"):
            continue
        try:
            data = json.loads(path.read_text())
        except (OSError, UnicodeError, ValueError):
            continue
        if isinstance(data, dict) and "challenge_module" in data and "solution_module" in data:
            configs.append(relative.as_posix())
    if configs != ["comparator.json"]:
        raise ValueError(f"expected only comparator.json; found {sorted(configs)}")

    config = json.loads((root / "comparator.json").read_text())
    if config.get("challenge_module") != "PermutohedronChallenge":
        raise ValueError("the sole Challenge must be PermutohedronChallenge")
    if config.get("solution_module") != "PermutohedronSolution":
        raise ValueError("the sole Solution must be PermutohedronSolution")
    if config.get("definition_names") != []:
        raise ValueError("all public definitions must remain fixed, with no definition holes")
    if config.get("enable_nanoda") is not True:
        raise ValueError("independent NanoDa replay must remain enabled")
    if set(config.get("permitted_axioms", [])) != {"propext", "Quot.sound", "Classical.choice"}:
        raise ValueError("the permitted axioms must remain the standard three")

    archive = root / "verification" / "legacy-split-statements"
    prior_names = []
    for filename in ("comparator.json.snapshot", "comparator-monodromy.json.snapshot",
                     "comparator-consequences.json.snapshot"):
        prior_names.extend(json.loads((archive / filename).read_text())["theorem_names"])
    selected = config.get("theorem_names", [])
    if len(prior_names) != 18 or len(set(prior_names)) != 18:
        raise ValueError("the historical comparison baseline must contain 18 distinct results")
    if len(selected) != 18 or set(selected) != set(prior_names):
        raise ValueError("the single config must select all 18 original declarations exactly once")

    statement = root / "PermutohedronChallenge.lean"
    text = statement.read_text()
    # The source scanner handles nested comments and all substantive proof holes.
    # Here the import/declaration layout is intentionally ordinary and line based.
    imports = re.findall(r"^import\s+(.+)$", text, re.MULTILINE)
    if imports != ["Mathlib"]:
        raise ValueError("the public statement must import only Mathlib")
    declarations = ["PermutohedronCover." + name for name in
                    re.findall(r"^theorem\s+(\S+)\s", text, re.MULTILINE)]
    if len(declarations) != 18 or set(declarations) != set(selected):
        raise ValueError("Challenge theorem inventory does not equal the 18 selected declarations")
    lines = len(text.splitlines())
    size = len(statement.read_bytes())
    if lines > 1000 or size > 100 * 1024:
        raise ValueError(f"Challenge exceeds Palomar's hard limit: {lines} lines, {size} bytes")
    if lines > 300 or size > 32 * 1024:
        print(f"WARNING: Challenge exceeds Palomar's preferred size: {lines} lines, {size} bytes")
    print(f"PASS: one config, one Mathlib-only Challenge, all 18 results retained ({lines} lines, {size} bytes)")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path,
                        default=pathlib.Path(__file__).resolve().parent.parent)
    args = parser.parse_args()
    try:
        check(args.root.resolve())
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
