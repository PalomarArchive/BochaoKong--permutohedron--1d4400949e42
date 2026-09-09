#!/usr/bin/env python3
"""Check generated source permalinks and the public circle definition's location."""
import argparse
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import subprocess


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.links = set()
        self.ids = set()
        self.source_links = []
        self.stack = []
        self.feed(path.read_text(encoding="utf-8"))

    def handle_starttag(self, tag, attrs):
        attributes = dict(attrs)
        is_source = (bool(self.stack) and self.stack[-1][1]) or bool(
            set(attributes.get("class", "").split()) & {"gh_link", "gh_nav_link"})
        if tag == "a" and is_source:
            self.source_links.append(attributes.get("href"))
        if tag not in {"area", "base", "br", "col", "embed", "hr", "img", "input",
                       "link", "meta", "param", "source", "track", "wbr"}:
            self.stack.append((tag, is_source))
        for key, value in attrs:
            if key == "href" and value:
                self.links.add(value)
            if key == "id" and value:
                self.ids.add(value)

    def handle_endtag(self, tag):
        for index in range(len(self.stack) - 1, -1, -1):
            if self.stack[index][0] == tag:
                del self.stack[index:]
                break


def check(root, mode):
    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=root, text=True).strip()

    commit = git("rev-parse", "HEAD")
    source_path = "PermutohedronCover/Main.lean"
    if mode == "github":
        origin = git("remote", "get-url", "origin").removesuffix(".git")
        if origin.startswith("git@github.com:"):
            origin = "https://github.com/" + origin.removeprefix("git@github.com:")
        if not origin.startswith("https://github.com/"):
            raise ValueError(f"expected a public GitHub origin, found {origin!r}")
        expected = f"{origin}/blob/{commit}/{source_path}"
    elif mode == "file":
        expected = "file://" + str((root / source_path).resolve())
    else:
        raise ValueError(f"unsupported documentation source mode {mode!r}")

    pages = root / "docbuild/.lake/build/doc/PermutohedronCover"
    main = Page(pages / "Main.html")
    if not main.source_links or any(link is None or link.split("#", 1)[0] != expected
                                    for link in main.source_links):
        raise ValueError(f"Main.html source links do not match {expected!r}: {main.source_links!r}")
    links = sorted(set(main.source_links))

    definition = "PermutohedronCover.positiveCircleLoop"
    locations = {name: definition in Page(pages / f"{name}.html").ids
                 for name in ("Meridians", "MonodromyContracts")}
    if locations != {"Meridians": True, "MonodromyContracts": False}:
        raise ValueError(f"incorrect circle-definition anchor placement: {locations!r}")
    return {"passed": True, "source_commit": commit, "source_mode": mode,
            "expected_main_source": expected, "main_source_links": links,
            "definition_id": definition, "anchor_present": locations}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--source-mode", choices=("file", "github"),
                        default=os.environ.get("DOCGEN_SRC", "file"))
    args = parser.parse_args()
    try:
        print(json.dumps(check(args.root.resolve(), args.source_mode), indent=2))
        return 0
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"FAIL: documentation check: {error}")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
