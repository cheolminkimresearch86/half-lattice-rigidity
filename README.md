# Half-Lattice Rigidity and a Stability Criterion for the Zeros of the Riemann Zeta Function

**Cheolmin Kim — v1.0.1, December 2026**

This repository is the release home of the v1.0.1 manuscript, its effectivity supplement, and the associated Lean formal-verification and reproducibility materials, including the W18-R9 coverage addendum.

## Mathematical scope

The paper establishes finite-order rigidity for stationary half-lattice point processes, a nonsimple example matching correlations through order three, an ergodic refinement, and quantitative stability. Its arithmetic transfer and effective thresholds assume RH where stated. The density-one essential-simplicity conclusion additionally assumes the stated gap condition (or ordinary AH-Pairs, which supplies that condition). Neither RH nor the simplicity of every zeta zero is proved. The constants are not optimized.

## Download and reproduce

The complete distribution is prepared as a single ZIP release asset:

- [GitHub Releases](https://github.com/cheolminkimresearch86/half-lattice-rigidity/releases)
- Asset: `RH_Work2_GitHub_Release_v1.0.1_20261213.zip`
- SHA-256: see [RELEASE_SHA256.txt](RELEASE_SHA256.txt).

If the asset is not yet listed, release publication is pending. The archive contains the 26-page article, the 16-page effectivity supplement, LaTeX sources, the frozen Lean source restoration kit, verification records, and license notices. Extract the distribution before running its instructions.

```sh
python3 scripts/verify_release.py
python3 scripts/restore_release.py /path/to/new-workdir
```

The first command checks the package's checksums; it is not a fresh kernel verification. The second restores the frozen source tree into a new directory. Follow the included QUICKSTART.md and archived build guides for the pinned Lean 4.36.0 toolchain and independent checkers. The two large raw proof streams are not redistributed in this release and can be regenerated from the archived source workflows.

## Verification

See [VERIFICATION.md](VERIFICATION.md) for the recorded verification scope and limitations. The union of the checked exports covers the specified 115 manuscript-mapped declarations (66 theorems and 49 definitions), with 82 explicit export targets. This is not a claim of independent human reproduction, journal acceptance, or verification of every project declaration by every checker.

## Licensing and citation

Author-owned original Lean code and reproduction programs: **Apache-2.0**. Author-owned manuscript and explanatory text: **CC BY 4.0**. Third-party materials retain their original terms. See [LICENSE.md](LICENSE.md) and [CITATION.cff](CITATION.cff). Full license texts and upstream notices accompany the distribution archive. No DOI is asserted until an actual deposit is registered.
