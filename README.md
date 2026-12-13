# Half-Lattice Rigidity and a Stability Criterion for the Zeros of the Riemann Zeta Function

**Cheolmin Kim — v1.0.1 (December 2026)**

## Palomar registration branch

This branch adapts the Lean development accompanying [Kim, v1.0.1](https://doi.org/10.5281/zenodo.25139613) to Lean's module system. The project is at the repository root. [Challenge.lean](Challenge.lean) states the comparison problems using Mathlib. [Solution.lean](Solution.lean) connects them to the development. [comparator.json](comparator.json) selects the targets in `Work2.Palomar`. Deliberate Challenge placeholders mark obligations for the Solution. Only `propext`, `Classical.choice` and `Quot.sound` are permitted in the proofs.

### Stationary processes

Take a locally finite counting process on the real line, stationary under all translations, with intensity one. A half-lattice means an arbitrary translate of the half-integers, possibly sample dependent. Distinct occurrence labels can occupy the same location. Agreement at order $n$ means equality of factorial correlations with the sine process for Schwartz tests with compact Fourier support inside $\sum_i|\xi_i|<2$. Pair masses anchor the first point in $[0,1)$ and use the second minus the first as displacement. Write $S(x)=\sin(\pi x)/(\pi x)$ with $S(0)=1$, and let $\rho$ denote distance to the half-integers.

| Target | Result and assumptions |
|---|---|
| T1 | Half-lattice support, finite local fourth moments and agreement at orders 2–4 force almost sure simplicity. The raw pair law is $\delta_0+\tfrac12\sum_{j\in\mathbb Z}(1-S(j/2)^2)\delta_{j/2}$, including the identical-label diagonal. |
| T2 | Under the same moment and correlation assumptions, without lattice support, fix $0<d<1/2$, $M\ge1$ and $r=\min(1/M,(1/2-d)/2)$. If the factorial mass with $\lvert u\rvert\le M$ and $\rho(u)\ge r$ is at most $M^{-2}$, the mass on $[-d,d]$ is at most $2\cdot10^8 M^{-1/4}$. |
| P1 | A half-lattice process with at most two particles per site matches through order three and has factorial mass $1/16$ at zero. It has positive probability of multiple points. |
| C2 | With ergodicity under real translations, half-lattice support, finite local third moments and agreement at orders 2 and 3 suffice for almost sure simplicity. |
| L1 | On the half-lattice, the third moment and order-three agreement force occupation at most two at every site almost surely. A double site excludes all opposite-parity sites. |
| L2 | With fourth moments and agreement at orders 2–4, a weighted factorial pair average converges in $L^2$ to the integral of $f(1-S^2)$. The real Schwartz window is nonnegative, has mass one and bounded Fourier support. The even real Schwartz test $f$ has Fourier support strictly inside $(-1/2,1/2)$. |

### Arithmetic and effective bounds

All seven targets here assume RH. Zero labels include analytic multiplicity. The six catalogue-based claims assert existence of the ordered enumeration and apply to every such enumeration. They keep positive heights up to one available as partners. TensorAccuracy labels zeros directly in the critical strip. Put $\phi(t)=t\log\lvert t\rvert/(2\pi)$ and $y_i=\phi(\gamma_i)$. For the short and defect densities count ordered pairs of distinct labels divided by $V$, anchoring $0<y_i\le V$ and allowing partners at all positive physical heights. The short window is $\lvert y_j-y_i\rvert\le d$. The defect window uses the two displacement tests in T2.

| Target | Result and assumptions |
|---|---|
| C1 | Given real $\varepsilon>0$ and $0<d<1/2$, set $M=\max(1,(400000000/\varepsilon)^4)$ and take $r$ as in T2. For all sufficiently large real $V$, short density at least $\varepsilon$ forces both defect densities at $(M,r)$ and $(2M,r/2)$ to be at least $M^{-2}$. |
| C1Subsequence | Along a sequence tending to infinity, vanishing defect density for each fixed positive window and tolerance forces vanishing short density for every fixed admissible $d$. |
| T3_ESH | Assume additionally that for each fixed $\tau>0$ only $o(V)$ anchored consecutive gaps have $\rho(y_{i+1}-y_i)\ge\tau$. The short densities vanish, the origin-bin mass tends to one and the simple-zero proportion tends to one. For ordered pairs of positive ordinates up to $T$ with normalized absolute gap in $(0,\ell]$, the limsup of the count divided by $N(T)$ as $T\to\infty$ tends to zero as $\ell\downarrow0$. Exceptional multiple zeros remain possible. |
| AHPairs | In the physical window $(T/\log^2 T,T]$, strong AH-Pairs implies ordinary AH-Pairs, which supplies the consecutive-gap premise of T3_ESH. The first implication passes from bounded unscaled to bounded normalized displacements. No converse or unconditional zero-spacing claim is made. |
| L3 | On signed unfolded ordinates, the factorial statistic averaged over shifts in $[0,V]$ tends to the sine determinant integral at each fixed order with the strict band above. At order one every Schwartz test is allowed. |
| C1Effective | For positive rational $\varepsilon$, one natural threshold works for both C1 bounds, simultaneously for every admissible real $d$ and every real $V$ at or above the threshold. |
| TensorAccuracy | For orders 2–4, rational frequencies $q_i$, positive integers $D,m$ and $\sum_i(\lvert q_i\rvert+1/D)<2$, the supplement's modulated product probes have error at most $1/m$ at every real height at or above the specified threshold. This uses the physical average over $[T,2T]$ at fixed scale $\log T/(2\pi)$. |

For T3_ESH, the origin bin counts ordered pairs including self-pairs in $(T/\log^2 T,T]$, with signed gap scaled by $\log T/(2\pi)$ lying in $(-\Delta/2,\Delta/2]$ and of magnitude at most $M$, divided by $\phi(T)$, for $0<\Delta\le1/2$ and $M\ge1$. For each fixed normalized cutoff in $(0,1/2)$, the theorem also gives vanishing density of distinct-label pairs up to $T$, including ties.

The two Challenge definition holes are natural-valued functions. The Solution supplies `height` from `effectiveV0Safe` and `Tensor.modulus` from `effectiveTensorModulusSafe`. C1Effective and TensorAccuracy constrain every output at a valid input by the universal bounds of S2 and S1, respectively. A larger valid threshold would also suffice. The original code supplies finite algorithms and equivalent reference implementations. No practical evaluation of these thresholds is claimed. The gap assumption is separate from RH. No result asserts simplicity of every zero.

### Evidence and scope

The v1.0.1 distribution records the earlier Lean checks, independent replays on selected declarations and the W18-R9 extension. Its 115 mapped entries include definitions. Those results predate the module port and cannot establish Comparator acceptance of this branch. The [source and automation disclosures](formalization.yaml) distinguish AI assistance in proving, checking and writing from the two AI critiques of an earlier manuscript. No human peer review, third-party reproduction or priority claim is implied. The author-owned code is Apache-2.0 and the author-owned paper and explanatory documents are CC BY 4.0. See [license scope](LICENSING_SCOPE.md) and [upstream credits](NOTICE.md).


### Reproduce the registration targets

Use the root project with Lean 4.36.0 and the committed manifest. On a machine
with a working Linux sandbox and the official toolchain, run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

The last step needs a working bubblewrap installation. It is distinct from
compiling the modules. Do not disable sandboxing to handle a permission
failure. The Challenge exceeds the advisory 300-line threshold. Keeping all
13 theorems and both witnesses in one file lets a reader inspect the shared
definitions together. Challenge holes are deliberate. The Solution uses
the W16 bridges and the AH-Pairs transfer from the R9 target list.
`Arith.GapPremise` spells out the manuscript gap condition. Its equivalence
to `Work2.Arithmetic.GapCondition` is `Work2.W16.Arith.gap_iff` at the actual enumeration.
The order isomorphism and finite prefixes in `Catalogue` provide only indexing.
The proofs construct the catalogue under RH and prove its uniqueness.

The following release notes concern the original distribution. To inspect
the original sources byte for byte, use its separate restoration commands.

## Archived v1.0.1 release

First public distribution of the unchanged mathematical manuscript, effectivity supplement, frozen Lean source and reproducibility records, including the W18-R9 independent-coverage addendum.

## Mathematical scope

The paper proves finite-order rigidity for stationary half-lattice point processes, a nonsimple three-order example, an ergodic refinement, and quantitative stability. Arithmetic transfer and effective thresholds assume RH where stated. The density-one essential-simplicity conclusion additionally assumes the stated gap condition (or ordinary AH-Pairs, which supplies that condition). Neither RH nor the simplicity of every zeta zero is proved. Numerical constants are not optimized.

## Citation and archival record

Kim, C. (2026). *Half-Lattice Rigidity and a Stability Criterion for the Zeros of the Riemann Zeta Function* (v1.0.1). Zenodo. [10.5281/zenodo.25139613](https://doi.org/10.5281/zenodo.25139613).

- [Zenodo record](https://zenodo.org/records/25139613)
- [Concept DOI (all versions)](https://doi.org/10.5281/zenodo.25139612)
- [Immutable v1.0.1 GitHub snapshot](https://github.com/cheolminkimresearch86/half-lattice-rigidity/tree/c0d12a27d91376a8c1851b61a2c43a5083df6793)

The archival record includes the paper, supplement, and complete distribution ZIP. Subsequent citation metadata commits do not change that frozen mathematical release.

## Download

- [Manuscript PDF (26 pages)](paper/manuscript.pdf)
- [Effectivity supplement PDF (16 pages)](paper/supplementary_material.pdf)
- [LaTeX source and bibliography](paper/)
- [Lean module port](source-kit/) — submission sources and upstream notices.
- [Original manuscript archive](archives/RH_Work2_W18R_Final_Manuscript_v1.0.1_20261212.zip)
- [Theorem–declaration map](verification/w18r/FINAL_THEOREM_DECLARATION_MAP.md)
- [Complete mapped coverage](verification/r9/COVERAGE_115.csv)
- [Verification scope](VERIFICATION.md)
- [Citation](CITATION.cff)
- [Complete frozen distribution checksum](RELEASE_SHA256.txt)

The complete original 22,812,792-byte distribution is stored as 20 consecutive binary parts under [release-parts/](release-parts/). This transport layout preserves the original ZIP byte for byte. It is not a GitHub Release asset.

## Restore the archived release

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

Author-owned licensable proof code and reproduction programs: Apache-2.0. Author-owned licensable paper and explanatory documentation: CC BY 4.0. Third-party materials retain their original licenses and notices. See [license scope](LICENSING_SCOPE.md) and the license texts and notices inside the reconstructed distribution.
