#!/usr/bin/env python3
"""Reproducible TOML 1.0.0 & `+++` front matter corpus fetcher for lean-toml.

Fetches:
  1. Official BurntSushi `toml-lang/toml-test` (tag `v2.2.0`, containing the exact
     `tests/files-toml-1.0.0` manifest of ~550+ official valid & invalid TOML 1.0.0 cases)
     into `test-data/toml-test/`.
  2. Real-world TOML files from Alok's repos (`alok/GwernPort/lakefile.toml`,
     `alok/alok.github.io/{crosspost/lakefile.toml,essays/lakefile.toml,assets/step_fn/pyproject.toml}`)
     into `test-data/real-world/alok-toml/`.
  3. Curated realistic TOML configs (Cargo.toml, lakefile.toml, pyproject.toml,
     Hugo/Zola site config, TOML 1.0.0 edge-case torture fixture) and Hugo/Zola `+++`
     Markdown front matter fixtures into `test-data/real-world/configs/` & `frontmatter/`.

Usage:
  cd tools && uv run fetch_corpus.py [--force]
"""

from __future__ import annotations

import argparse
import base64
import json
import shutil
import subprocess
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
TEST_DATA_DIR = REPO_ROOT / "test-data"
TOML_TEST_DIR = TEST_DATA_DIR / "toml-test"
REAL_WORLD_DIR = TEST_DATA_DIR / "real-world"
ALOK_TOML_DIR = REAL_WORLD_DIR / "alok-toml"
CONFIGS_DIR = REAL_WORLD_DIR / "configs"
FM_DIR = REAL_WORLD_DIR / "frontmatter"

TOML_TEST_REPO = "https://github.com/toml-lang/toml-test.git"
TOML_TEST_TAG = "v2.2.0"

ALOK_TOML_SOURCES: list[tuple[str, str]] = [
    ("alok/GwernPort", "lakefile.toml"),
    ("alok/alok.github.io", "crosspost/lakefile.toml"),
    ("alok/alok.github.io", "essays/lakefile.toml"),
    ("alok/alok.github.io", "assets/step_fn/pyproject.toml"),
]

CURATED_CONFIGS: dict[str, str] = {
    "lakefile-reservoir-style.toml": """\
name = "toml"
version = "0.1.0"
description = "Zero-dependency TOML 1.0.0 parser, emitter, and +++ front matter library for Lean 4"
keywords = ["toml", "parser", "serialization", "frontmatter", "config"]
license = "Apache-2.0"
licenseFiles = ["LICENSE"]
reservoir = true
testDriver = "tomlTest"

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false

[[lean_lib]]
name = "Toml"

[[lean_exe]]
name = "toml-cli"
root = "Main"

[[lean_exe]]
name = "tomlTest"
root = "Test"
""",
    "cargo-workspace-complex.toml": """\
[workspace]
resolver = "2"
members = ["crates/core", "crates/cli"]

[workspace.package]
version = "1.4.2"
edition = "2024"
authors = ["Alok Singh <alok@example.com>"]
license = "MIT OR Apache-2.0"

[workspace.dependencies]
serde = { version = "1.0", features = ["derive", "rc"] }
tokio = { version = "1.40", default-features = false, features = ["rt-multi-thread", "macros"] }

[profile.release]
opt-level = 3
lto = "thin"
codegen-units = 1
strip = true

[[bin]]
name = "app"
path = "src/main.rs"

[[bin]]
name = "worker"
path = "src/worker.rs"
required-features = ["async"]
""",
    "hugo-zola-site-config.toml": """\
baseURL = "https://alok.blog/"
languageCode = "en-us"
title = "Alok Singh's Essays"
paginate = 20
enableRobotsTXT = true

[params]
author = "Alok Singh"
math = true
description = '''
Essays on formal verification, Lean 4,
and systems engineering.
'''
build_date = 2026-11-27T17:15:00-08:00

[taxonomies]
tag = "tags"
category = "categories"

[[menu.main]]
name = "Essays"
url = "/essays/"
weight = 1

[[menu.main]]
name = "Papers"
url = "/papers/"
weight = 2
""",
    "toml-1.0.0-spec-torture.toml": """\
# Full TOML 1.0.0 feature matrix
title = "TOML 1.0.0 Torture Test"
"" = "empty key"
"quoted.key" = "literal dot in key"
'literal "key"' = 123
bare-key_123 = true
a.b.c = "dotted key"
a.b.d = 42

[strings]
basic = "escapes: \\b\\t\\n\\f\\r\\\"\\\\\\u03BB\\U0001F680"
ml_basic = \"\"\"
First newline trimmed.
Line folding \\
    skips whitespace & newlines.
Trailing quotes ""ok""!\"\"\"
literal = 'C:\\Users\\alok\\notes\\no-escapes'
ml_literal = '''
Raw multiline
with \\backslash and "quotes"'''

[numbers]
zero = 0
pos_int = +99
neg_int = -42
underscored = 1_000_000
hex = 0xdead_beef
oct = 0o755
bin = 0b1101_0110
max_i64 = 9223372036854775807
min_i64 = -9223372036854775808
flt_simple = 3.14159
flt_exp = 5e+22
flt_both = -2E-2
flt_under = 224_617.445_991_228
pos_inf = inf
plus_inf = +inf
neg_inf = -inf
nan_val = nan
pos_nan = +nan
neg_nan = -nan

[datetimes]
odt_utc = 1979-05-27T07:32:00Z
odt_offset = 1979-05-27T00:32:00-07:00
odt_frac = 1979-05-27T00:32:00.999999-07:00
odt_space = 1979-05-27 07:32:00Z
ldt = 1979-05-27T07:32:00.123456
ld = 1979-05-27
lt = 07:32:00.500

[collections]
heterogeneous = [1, "two", 3.0, true, [4, 5], { k = "v" }]
inline = { x = 1, y = 2, nested = { a = true } }

[[products]]
name = "Hammer"
sku = 738594937

[[products]]

[[products]]
name = "Nail"
sku = 284758393
color = "gray"
""",
}

CURATED_FRONTMATTER_DOCS: dict[str, str] = {
    "hugo-post-basic.md": """\
+++
title = "Building Zero-Dependency Parsers in Lean 4"
date = 2026-11-27T17:00:00Z
draft = false
tags = ["lean4", "toml", "parsers"]
weight = 10

[extra]
math = true
toc = true
+++
# Introduction

This is a Hugo/Zola style Markdown post with `+++` TOML front matter.

+++
Not a closing delimiter — part of body!
""",
    "zola-post-multiline.md": """\
+++
title = "Notes on λ-Calculus"
date = 2026-11-20
description = '''
A concise overview of typed lambda calculus
and dependent type theory.
'''
[taxonomies]
tags = ["logic", "types"]
+++
Body paragraph starts right here.
""",
    "plain-markdown-no-fm.md": """\
# No Front Matter

Just regular Markdown text without opening `+++`.
""",
    "empty-toml-fm.md": """\
+++
+++
Body after empty TOML front matter.
""",
}


def run_cmd(
    args: list[str], cwd: Path | None = None, check: bool = True
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(args, cwd=cwd, text=True, capture_output=True, check=check)


def fetch_toml_test(force: bool) -> dict[str, Any]:
    if force and TOML_TEST_DIR.exists():
        shutil.rmtree(TOML_TEST_DIR)
    if not TOML_TEST_DIR.exists():
        TOML_TEST_DIR.parent.mkdir(parents=True, exist_ok=True)
        print(f"[fetch] Cloning toml-lang/toml-test ({TOML_TEST_TAG}) -> {TOML_TEST_DIR}")
        run_cmd(
            [
                "git",
                "clone",
                "--depth",
                "1",
                "--branch",
                TOML_TEST_TAG,
                TOML_TEST_REPO,
                str(TOML_TEST_DIR),
            ]
        )
    else:
        print(f"[fetch] toml-test already exists at {TOML_TEST_DIR}")

    sha = run_cmd(["git", "rev-parse", "HEAD"], cwd=TOML_TEST_DIR).stdout.strip()
    list_10 = TOML_TEST_DIR / "tests" / "files-toml-1.0.0"
    valid_count = 0
    invalid_count = 0
    if list_10.is_file():
        for ln in list_10.read_text(encoding="utf-8").splitlines():
            s = ln.strip()
            if s.startswith("valid/") and s.endswith(".toml"):
                valid_count += 1
            elif s.startswith("invalid/") and s.endswith(".toml"):
                invalid_count += 1
    return {
        "repo": TOML_TEST_REPO,
        "tag": TOML_TEST_TAG,
        "commit": sha,
        "files_toml_1_0_0_exists": list_10.is_file(),
        "toml_1_0_0_valid_cases": valid_count,
        "toml_1_0_0_invalid_cases": invalid_count,
        "toml_1_0_0_total": valid_count + invalid_count,
    }


def fetch_alok_tomls(force: bool) -> dict[str, Any]:
    if force and ALOK_TOML_DIR.exists():
        shutil.rmtree(ALOK_TOML_DIR)
    ALOK_TOML_DIR.mkdir(parents=True, exist_ok=True)
    fetched: list[str] = []
    failed: list[str] = []
    if shutil.which("gh") is None:
        return {"fetched_count": 0, "fetched": [], "failed": [f"{r}:{p}" for r, p in ALOK_TOML_SOURCES]}

    for repo, rel in ALOK_TOML_SOURCES:
        repo_short = repo.split("/")[-1]
        dest = ALOK_TOML_DIR / f"{repo_short}__{rel.replace('/', '__')}"
        if dest.exists() and not force:
            fetched.append(dest.name)
            continue
        proc = run_cmd(["gh", "api", f"repos/{repo}/contents/{rel}"], check=False)
        if proc.returncode != 0:
            failed.append(f"{repo}:{rel}")
            continue
        try:
            obj = json.loads(proc.stdout)
            dest.write_bytes(base64.b64decode(obj["content"]))
            fetched.append(dest.name)
        except Exception:
            failed.append(f"{repo}:{rel}")
    return {"fetched_count": len(fetched), "fetched": fetched, "failed": failed}


def write_curated(force: bool) -> dict[str, Any]:
    for d in (CONFIGS_DIR, FM_DIR):
        if force and d.exists():
            shutil.rmtree(d)
        d.mkdir(parents=True, exist_ok=True)

    cfg_names: list[str] = []
    for name, content in CURATED_CONFIGS.items():
        (CONFIGS_DIR / name).write_text(content, encoding="utf-8")
        cfg_names.append(name)

    fm_names: list[str] = []
    for name, content in CURATED_FRONTMATTER_DOCS.items():
        (FM_DIR / name).write_text(content, encoding="utf-8")
        fm_names.append(name)

    return {"curated_configs": cfg_names, "frontmatter_fixtures": fm_names}


def main() -> int:
    parser = argparse.ArgumentParser(description="Fetch toml-test and real-world TOML corpora.")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()

    tt = fetch_toml_test(args.force)
    alok = fetch_alok_tomls(args.force)
    cur = write_curated(args.force)

    manifest = {
        "fetched_at_utc": datetime.now(timezone.utc).isoformat(),
        "toml_test": tt,
        "alok_toml": alok,
        "curated": cur,
    }
    (TEST_DATA_DIR / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
