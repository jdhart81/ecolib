# Contributing to EcoLib

Outside readers find things the kernel cannot: Lean checks that a proof matches its statement, not that the
statement says what its description claims. That is where help counts most.

## Three ways to help

1. **Break a result.** Pick one module and compare its doc comment with its theorem. Look for a hypothesis
   that is hidden, impossible to meet, or carries the whole conclusion. Report it at
   [Viridis Canon](https://github.com/jdhart81/viridis-canon/issues/new) with the EcoLib version, the
   module name and the theorem name. Accepted findings are credited; there is no cash reward.
2. **Use it and tell us what broke.** Import EcoLib in your own project and
   [open an issue](https://github.com/jdhart81/ecolib/issues/new) with your Lean version and the first error.
3. **Test a prover.** [Eco-Lean Bench](https://huggingface.co/datasets/viridis-research/eco-lean-bench) is
   the same kind of results with the proofs removed.

## Before you open a pull request

A daily job writes most of this repository, so a direct edit to these files is lost at the next release:

- `EcoLib/`, `EcoLib.lean`, `provenance/`
- `README.md`, `CHANGELOG.md`, `CITATION.cff`, `NOTICE`, `lakefile.toml`
- `.github/workflows/ci.yml`, `scripts/audit.py`

For a proof or statement fix, open an issue with the corrected Lean, or send the pull request to
[Viridis Canon](https://github.com/jdhart81/viridis-canon), where the sources live. Other files here take
pull requests directly.

## Check your copy

    lake exe cache get
    lake build
    python3 scripts/audit.py

The first build is large. To check one module: `lake build EcoLib.Alignment.CertificationComplexity`.

## Security

Report a way to pass the checks with an invalid proof privately, as described in [SECURITY.md](SECURITY.md).

## License

Contributions are licensed under Apache-2.0, the same as the library. Submit only work you have the right to
license that way.
