# Half-Lattice Rigidity and a Stability Criterion for the Zeros of the Riemann Zeta Function

**Cheolmin Kim — v1.0.1 (December 2026)**

First public distribution of the unchanged mathematical manuscript, effectivity supplement, frozen Lean source and reproducibility records, including the W18-R9 independent-coverage addendum.

## Mathematical scope

The paper proves finite-order rigidity for stationary half-lattice point processes, a nonsimple three-order example, an ergodic refinement, and quantitative stability. Arithmetic transfer and effective thresholds assume RH where stated. The density-one essential-simplicity conclusion additionally assumes the stated gap condition (or ordinary AH-Pairs, which supplies that condition). Neither RH nor the simplicity of every zeta zero is proved. Numerical constants are not optimized.

## Citation and archival record

Kim, C. (2026). *Half-Lattice Rigidity and a Stability Criterion for the Zeros of the Riemann Zeta Function* (v1.0.1). Zenodo. [10.5281/zenodo.25139613](https://doi.org/10.5281/zenodo.25139613).

- [Zenodo record](https://zenodo.org/records/25139613)
- [Hexagon preprint (hexagon:2612.02620v1)](https://hexagonmath.org/2612.02620v1) — published on 16 December 2026; manuscript version 1.0.1.
- [Concept DOI (all versions)](https://doi.org/10.5281/zenodo.25139612)
- [Immutable v1.0.1 GitHub snapshot](https://github.com/cheolminkimresearch86/half-lattice-rigidity/tree/c0d12a27d91376a8c1851b61a2c43a5083df6793)

The archival record includes the paper, supplement, and complete distribution ZIP. Subsequent citation metadata commits do not change that frozen mathematical release.

## Download

- [Manuscript PDF (26 pages)](paper/manuscript.pdf)
- [Effectivity supplement PDF (16 pages)](paper/supplementary_material.pdf)
- [LaTeX source and bibliography](paper/)
- [Lean source browsing mirror](source-kit/) — exact source files and upstream notices; restore the full distribution before building.
- [Original manuscript archive](archives/RH_Work2_W18R_Final_Manuscript_v1.0.1_20261212.zip)
- [Theorem–declaration map](verification/w18r/FINAL_THEOREM_DECLARATION_MAP.md)
- [Complete mapped coverage](verification/r9/COVERAGE_115.csv)
- [Verification scope](VERIFICATION.md)
- [Citation](CITATION.cff)
- [Complete frozen distribution checksum](RELEASE_SHA256.txt)

The complete original 22,812,792-byte distribution is stored as 20 consecutive binary parts under [release-parts/](release-parts/). This transport layout preserves the original ZIP byte for byte. It is not a GitHub Release asset.

## Reproduce

Clone this repository or download its GitHub-generated source archive and extract it. With Python 3.11 or later, run:

```sh
python3 assemble_release.py --extract release-v1.0.1
cd release-v1.0.1
python3 scripts/verify_release.py
python3 scripts/restore_release.py ../work2-restored
```

The first command reconstructs the exact original ZIP and verifies every transport part and the complete SHA-256. The second checks the original 64-file manifest, all three archived manifests and unchanged paper copies. The third restores the exact W17 source kit. Follow the included QUICKSTART.md and the restored guides for the pinned Lean 4.36.0 environment and W17/R9 kernel runs. These integrity checks are not a new kernel verification. The two large proof streams are excluded and can be regenerated with the archived workflows.

The recorded W17 and R9 exports cover all 115 specified manuscript-mapped declarations (66 theorems, 49 definitions), including 82 explicit export targets. See VERIFICATION.md for the precise scope, assumptions, and limitations. No independent human reproduction or journal acceptance is claimed.

## License

Author-owned licensable proof code and reproduction programs: Apache-2.0. Author-owned licensable paper and explanatory documentation: CC BY 4.0. Third-party materials retain their original licenses and notices. See LICENSE.md and the license texts and notices inside the reconstructed distribution.
