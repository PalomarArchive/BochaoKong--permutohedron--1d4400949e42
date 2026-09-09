#!/usr/bin/env python3
"""Reproduce the independent consolidated-statement audit without project imports.

All compilations and generated artifacts are confined to a new output directory.
This is semantic comparison evidence, not the actual Comparator or kernel replay.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
ARCHIVE = ROOT / "verification/legacy-split-statements"
IDENTITY = json.loads((HERE / "baseline.json").read_text())
MODULES = {
    "legacy-main": "PermutohedronChallenge",
    "legacy-monodromy": "ChallengeMonodromy",
    "legacy-consequences": "ChallengeConsequences",
    "unified": "PermutohedronChallenge",
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def strip_comments(text):
    chars = list(text)
    i = depth = 0
    string = False
    while i < len(text):
        if depth:
            if text[i:i + 2] == "/-":
                depth += 1
                chars[i:i + 2] = "  "
                i += 2
            elif text[i:i + 2] == "-/":
                depth -= 1
                chars[i:i + 2] = "  "
                i += 2
            else:
                if text[i] != "\n":
                    chars[i] = " "
                i += 1
        elif string:
            if text[i] == "\\":
                i += 2
            else:
                string = text[i] != '"'
                i += 1
        elif text[i:i + 2] == "/-":
            depth = 1
            chars[i:i + 2] = "  "
            i += 2
        elif text[i:i + 2] == "--":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            chars[i:end] = " " * (end - i)
            i = end
        else:
            string = text[i] == '"'
            i += 1
    assert depth == 0 and not string, "Unclosed source comment/string"
    return "".join(chars)


def declarations(text):
    source = strip_comments(text)
    hits = list(re.finditer(
        r"^(?:@\[[^\n]*\]\s*)?(abbrev|def|structure|theorem)\s+([\w.]+)",
        source, re.M))
    result = {}
    for index, match in enumerate(hits):
        block = source[match.start():hits[index + 1].start()
                       if index + 1 < len(hits) else len(source)]
        block = re.split(
            r"(?m)^(?:end(?:\s+\w+)?|noncomputable section|open\b|namespace\b)",
            block)[0]
        # These contracts contain no string literals in computational data.
        # Reject that case rather than collapsing significant literal whitespace.
        assert '"' not in block, "Review string literals before normalizing whitespace"
        name = match.group(2)
        assert name not in result, name
        result[name] = {"kind": match.group(1), "text": " ".join(block.split())}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output:
        output = args.output.resolve()
        output.mkdir(parents=True, exist_ok=False)
    else:
        output = Path(tempfile.mkdtemp(prefix="permutohedron-single-statement-audit-"))

    for record in IDENTITY["archive_files"]:
        actual = sha256((ARCHIVE / record["archive_file"]).read_bytes())
        assert actual == record["sha256"], record["archive_file"]

    contents = {
        key: ((ROOT if key == "unified" else ARCHIVE) / (module + ".lean")).read_text()
        for key, module in MODULES.items()
    }
    old = {}
    parsed = {}
    for key, text in contents.items():
        parsed[key] = declarations(text)
        if key == "unified":
            continue
        for name, value in parsed[key].items():
            if name in old:
                assert old[name] == value, (key, name, "legacy copies differ")
            old[name] = value
    assert old == parsed["unified"], "Theorem/definition text changed"
    theorem_names = {"PermutohedronCover." + name for name, decl in old.items()
                     if decl["kind"] == "theorem"}
    fixed_names = {"PermutohedronCover." + name for name, decl in old.items()
                   if decl["kind"] != "theorem"}
    assert len(theorem_names) == 18 and len(fixed_names) == 21
    config_bytes = (ROOT / "comparator.json").read_bytes()
    config = json.loads(config_bytes)
    assert len(config["theorem_names"]) == 18
    assert set(config["theorem_names"]) == theorem_names
    assert config["challenge_module"] == "PermutohedronChallenge"
    assert config["solution_module"] == "PermutohedronSolution"
    assert config["definition_names"] == [] and config["enable_nanoda"] is True
    assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    assert sha256(contents["unified"].encode()) == IDENTITY["unified_sha256"]
    assert sha256(config_bytes) == IDENTITY["config_sha256"]

    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == IDENTITY["mathlib_revision"]
    assert (ROOT / "lean-toolchain").read_text().strip() == IDENTITY["lean_toolchain"]
    packages = ROOT / manifest["packagesDir"]
    mathlib_manifest = json.loads((packages / "mathlib/lake-manifest.json").read_text())
    allowed = {"mathlib", *(p["name"] for p in mathlib_manifest["packages"])}
    closure = os.pathsep.join(str((packages / name / ".lake/build/lib/lean").resolve())
                              for name in sorted(allowed))
    lean = subprocess.check_output(["lake", "env", "which", "lean"],
                                   cwd=ROOT, text=True).strip()
    template = (HERE / "Dump.lean.template").read_text()

    def compile_and_dump(key):
        folder = output / key
        folder.mkdir()
        module = MODULES[key]
        source = folder / (module + ".lean")
        source.write_text(contents[key])
        env = os.environ.copy()
        env["LEAN_PATH"] = closure
        env.pop("LEAN_SRC_PATH", None)
        compile_result = subprocess.run(
            [lean, "--root=" + str(folder), str(source), "-o", str(folder / (module + ".olean"))],
            cwd=folder, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (folder / "compile.log").write_text(compile_result.stdout)
        assert compile_result.returncode == 0, (key, compile_result.stdout)
        assert compile_result.stdout.count("declaration uses `sorry`") == len(
            [d for d in parsed[key].values() if d["kind"] == "theorem"])
        dump = template.replace("@MODULE@", module).replace("@OUTPUT@", str(folder / "declarations.json"))
        (folder / "Dump.lean").write_text(dump)
        env["LEAN_PATH"] = str(folder) + os.pathsep + closure
        dump_result = subprocess.run([lean, "--root=" + str(folder), str(folder / "Dump.lean")],
                                     cwd=folder, env=env, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (folder / "dump.log").write_text(dump_result.stdout)
        assert dump_result.returncode == 0, (key, dump_result.stdout)
        return key, {d["name"]: d for d in json.loads((folder / "declarations.json").read_text())}

    print("Audit output:", output, flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        environments = dict(pool.map(compile_and_dump, MODULES))
    unified = environments["unified"]
    comparisons, binder_differences, type_checks = [], [], set()
    reference_fields = {"type_constants", "value_constants"}
    for key in MODULES:
        if key == "unified":
            continue
        selected = {"PermutohedronCover." + n for n, d in parsed[key].items()
                    if d["kind"] == "theorem"}
        raw_equal = 0
        for name, declaration in environments[key].items():
            assert name in unified, name
            raw_fields = [f for f in declaration if f not in
                          ({"type_alpha", "value_alpha"} | reference_fields)
                          and not (f == "value" and name in selected)]
            alpha_fields = [f for f in declaration if f not in
                            ({"type", "value"} | reference_fields)
                            and not (f == "value_alpha" and name in selected)]
            assert all(declaration[f] == unified[name][f] for f in alpha_fields), (key, name)
            unequal = [f for f in raw_fields if declaration[f] != unified[name][f]]
            if unequal:
                assert key == "legacy-consequences", (key, name)
                assert all(environments["legacy-main"][name][f] == unified[name][f]
                           for f in raw_fields), (name, "not a preexisting difference")
                for field in unequal:
                    assert declaration[field].replace("ChallengeConsequences", "PermutohedronChallenge") == unified[name][field]
                binder_differences.append({"declaration": name, "fields": unequal})
            else:
                raw_equal += 1
            if name in selected:
                assert declaration["type"] == unified[name]["type"], name
                type_checks.add(name)
        comparisons.append({"source": key, "environment_declarations": len(environments[key]),
                            "raw_exact_equal": raw_equal,
                            "binder_name_normalized_equal": len(environments[key])})
    assert type_checks == theorem_names
    assert len(binder_differences) == 5

    visited = set()
    work = [constant for name in theorem_names for constant in unified[name]["type_constants"]]
    while work:
        name = work.pop()
        if name in visited or name not in unified:
            continue
        visited.add(name)
        work.extend(unified[name]["type_constants"])
        if name not in theorem_names:
            work.extend(unified[name]["value_constants"] or [])
    assert fixed_names <= visited, sorted(fixed_names - visited)
    assert (ROOT / "PermutohedronChallenge.lean").read_text() == contents["unified"]
    result = {
        "status": "PASS_SEMANTIC_FREEZE",
        "baseline_commit": IDENTITY["baseline_commit"],
        "unified_sha256": IDENTITY["unified_sha256"],
        "config_sha256": IDENTITY["config_sha256"],
        "unified_lines": len(contents["unified"].splitlines()),
        "unified_bytes": len(contents["unified"].encode()),
        "selected_theorem_names": sorted(theorem_names),
        "fixed_explicit_declarations": sorted(fixed_names),
        "fixed_declarations_reached_from_selected_types": len(fixed_names & visited),
        "normalized_source_declarations_identical": 39,
        "raw_elaborated_selected_theorem_types_identical": len(type_checks),
        "mathlib_only_compilations_passed": 4,
        "permitted_dependency_closure": sorted(allowed),
        "environment_comparisons": comparisons,
        "preexisting_hygienic_binder_differences": binder_differences,
        "normalization_scope": "Only names of lam/forallE/letE binders; constants, metadata, binder info, levels and available proof bodies retained",
        "raw_declaration_dump_sha256": {key: sha256((output / key / "declarations.json").read_bytes()) for key in MODULES},
        "limitation": "Does not replace actual unified Comparator or NanoDa/Lean replay",
    }
    (output / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
