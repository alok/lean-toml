# lean-toml Differential Testing, DoS, & `+++` Front Matter Harness

Reproducible BurntSushi `toml-test` (TOML 1.0.0) conformance runner, grammar/mutation
differential fuzzer with `ddmin` shrinking, `+++` Markdown front matter differential
harness, and TOML DoS/security stress suite.

## Quickstart

```bash
# 1. Fetch official toml-test (v2.2.0, files-toml-1.0.0 = 679 cases) + real-world TOMLs
cd tools && uv run fetch_corpus.py

# 2. Benchmark TOML 1.0.0 reference oracles
uv run suite_runner.py --benchmark-oracles
uv run suite_runner.py --engine tomllib --check-real-world
uv run frontmatter_test.py --target tomllib --oracle rtoml

# 3. Run against Lean toml-cli (single or fast manifest batch mode)
uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/toml-cli --check-encode --check-real-world
uv run frontmatter_test.py --target lean-batch --bin ../.lake/build/bin/toml-cli
uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/toml-cli --count 2000 --dos
uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/toml-cli --replay-regressions

# 4. Self-test harness & strict mypy
uv run mypy fetch_corpus.py tagged_json.py oracle.py suite_runner.py frontmatter_test.py diff_fuzz.py test_harness.py
uv run pytest -v test_harness.py
```

## Expected Lean `toml-cli` Protocol

### Single-input commands (stdin -> stdout, exit 0 on valid, non-zero on error)
- `toml-cli decode`: stdin TOML -> stdout BurntSushi `toml-test` tagged JSON (`{"type": ..., "value": ...}`)
- `toml-cli encode`: stdin BurntSushi tagged JSON -> stdout TOML 1.0.0
- `toml-cli frontmatter`: stdin Markdown (`+++`) -> stdout JSON `{"hasFrontMatter": bool, "data": <tagged-json>, "body": str, "bodyStartLine": int}`

### Fast Manifest Batch Protocol (`===CASE <id> OK|ERR <utf8_byte_len>`)
- `toml-cli batch-decode <manifest.tsv>`: `<id>\t<filepath>`
- `toml-cli batch-encode <manifest.tsv>`: `<id>\t<filepath>`
- `toml-cli batch-frontmatter <manifest.tsv>`: `<id>\t<filepath>`
