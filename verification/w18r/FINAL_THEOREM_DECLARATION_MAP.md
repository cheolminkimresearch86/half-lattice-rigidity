# Final theorem map

## Reading the evidence

Theorems, lemmas, corollaries and propositions have separate counters. T, L, C and P identify those counters. The keys stay the same as in v0.9.4. [The statement comparison](STATEMENT_DIFF.md) records the TeX labels and source lines. The suffixes distinguish mathematical conclusions or implementations within one printed result.

The [declaration index](THEOREM_INDEX.tsv) is the machine-readable part of this map. Each row gives the fully qualified Lean name, module, W17-relative path, line, source digest, transitive axiom set, line in `dependencies.log`, line interval in `terminals.log` when queried, proof-export line when present, direct root bit if selected and the list of all covering root bits. [Type extracts](TYPE_EXTRACT.txt) reproduce the corresponding W17 output. The source paths below start at `external-checks/` unless they begin with `port/`.

**Verification for every row below.** W17 accepted the local declarations in Lean replay. All 15 comparison proofs are also selected roots of the W17 export checked by Lean's leanchecker, Nanoda and Con-Ron in verified mode. Their zero-based root indices are in the last column. The implementation and target of each row occur under that root in the W17 inventory. All comparison proofs, targets and primary implementation declarations in the table have exactly the transitive axiom set {propext, Classical.choice, Quot.sound}. RH and the gap premise occur in the propositions. They are absent from the axiom set. W18 inspected frozen evidence without rebuilding Lean. See [scope and limits](FORMALIZATION_SCOPE.md).

| Key | Implementation and source | Independent target and proof | Root |
|---|---|---|---:|
| T1 | `Work2.W8.half_lattice_simplicity_printed` in `port/Work2/W8Exact.lean:98` and `Work2.W8.printed_pair_measure` in `port/Work2/PrintedPairMeasure.lean:12` | `Work2.W16.Process.Theorem1` by `Work2.W16.Process.theorem1_match` | 49 |
| T2 | `Work2.W8.theorem_two_printed` in `port/Work2/PrintedStability.lean:14` | `Work2.W16.Process.Theorem2` by `Work2.W16.Process.theorem2_match` | 50 |
| L1 | `Work2.Model.half_lattice_confinement` in `port/Work2/OrderThree.lean:50` | `Work2.W16.Process.Lemma1` by `Work2.W16.Process.lemma1_match` | 53 |
| L2 | `Work2.pair_self_averaging` in `port/Work2/SelfAveragingGeneral.lean:16` | `Work2.W16.Process.Lemma2` by `Work2.W16.Process.lemma2_match` | 55 |
| C2 | `Work2.Model.ergodic_half_lattice_simplicity` in `port/Work2/OrderThree.lean:60` | `Work2.W16.Process.Corollary2` by `Work2.W16.Process.corollary2_match` | 51 |
| P1 | `Work2.Suspension.proposition_one` in `port/Work2/PropositionOne.lean:34` | `Work2.W16.Process.Proposition1` by `Work2.W16.Process.proposition1_match` | 52 |
| L3 | `Work2.Arithmetic.lemma_three` in `W14Arithmetic.lean:15` | `Work2.W16.Arith.Translated` by `Work2.W16.Arith.translated_match` | 24 |
| C1-real | `Work2.Arithmetic.arithmetic_corollary_one` in `W14Arithmetic.lean:35` | `Work2.W16.Arith.Stability` by `Work2.W16.Arith.stability_match` | 22 |
| C1-seq | `Work2.Arithmetic.arithmetic_subsequence` in `W14Subsequence.lean:13` | `Work2.W16.Arith.Subsequence` by `Work2.W16.Arith.subsequence_match` | 23 |
| C1-rate | `Work2.Arithmetic.CountBridge.effectiveTensorModulus_spec` in `W15Final.lean:29` | `Work2.W16.Effective.Accuracy` by `Work2.W16.Effective.tensor_match` | 38 |
| C1-rate-safe | `Work2.Arithmetic.CountBridge.effectiveTensorModulusSafe_spec` in `W16SafeV.lean:52` | `Work2.W16.Effective.Accuracy` by `Work2.W16.Effective.tensor_safe_match` | 39 |
| C1-height | `Work2.Arithmetic.CountBridge.effectiveV0_spec` in `W15Final.lean:34` | `Work2.W16.Effective.Uniform` by `Work2.W16.Effective.height_match` | 40 |
| C1-height-safe | `Work2.Arithmetic.CountBridge.effectiveV0Safe_spec` in `W16SafeV.lean:57` | `Work2.W16.Effective.Uniform` by `Work2.W16.Effective.height_safe_match` | 41 |
| T3 | `Work2.Arithmetic.theorem_three` in `W14Arithmetic.lean:44` | `Work2.W16.Arith.Consequence` by `Work2.W16.Arith.consequence_match` | 33 |
| T3-ESH | `Work2.Arithmetic.theorem_three_esh` in `W14Spacing.lean:64` | `Work2.W16.Arith.EssentialSimplicity` by `Work2.W16.Arith.esh_match` | 31 |

**Supplement.** In `supplementary_material.tex`, Theorem S1 (`thm:rate`, Rational probes) is C1-rate, with the equal reference implementation C1-rate-safe. Theorem S2 (`thm:uniform`, Uniform height for Corollary 1) is C1-height, with C1-height-safe. These two statements use exactly the same four check roots as the main-paper rate and uniformity rows. The independent targets are at `W16EffectiveSpec.lean:29,36` and the four applications at `W16EffectiveMatch.lean:77–84`. S1 uses a physical-height bound and S2 an unfolded-length bound.

## Mathematical scope

### Stationary processes

T1, T2, L1, L2, C2 and P1 require neither RH nor a premise on zeta gaps. The baseline is a measurable locally finite counting process of nonnegative integral multiplicities with law invariant under every real translation and expectation measure equal to Lebesgue measure. A local moment of order k is finite on each bounded interval. In a grid hypothesis the support almost surely lies in some translate of the half-integers. No phase independence is assumed.

Write S(x) = sin(πx)/(πx) with S(0) = 1. Agreement at order n equates the expectation of the sum of F over ordered injections into occurrence labels with the integral of F against det[S(xᵢ−xⱼ)]. The tests are complex Schwartz functions whose Fourier transforms, using exp(−2πi x·ξ), have compact topological support inside ∑ᵢ |ξᵢ| < 2. Let ρ(u) denote distance to the half-integers. Pair windows anchor the first occurrence in [0,1) and take the displacement second minus first.

* **T1.** With a local fourth moment, grid support and agreement at orders 2–4, the process is almost surely simple. The raw reduced pair law, including identical labels, agrees on every Borel set with δ₀ + ∑_{j∈ℤ} ((1−S(j/2)²)/2) δ_{j/2}. The summand at j = 0 vanishes.
* **T2.** With the fourth moment and orders 2–4, for every real 0 < d < 1/2 and M ≥ 1 let r = min(1/M,(1/2−d)/2). If the factorial pair mass of |u| ≤ M and ρ(u) ≥ r is at most M⁻², then the factorial mass of [−d,d] is at most 200000000 M^(−1/4). This explicit deterministic bound needs no grid support.
* **L1.** With the third moment, grid support and the identity at order 3, on one event of probability one all sites have count at most two. If site j has two occurrences then every k with odd k−j has count zero. A site is identified by its half-open cell. The assertion includes the empty configuration.
* **L2.** With the fourth moment and orders 2–4, choose real Schwartz functions f,w. Require f even with Fourier support in (−b,b), b < 1/2, and w nonnegative of integral one with Fourier support in [−B,B]. The sum of w(xᵢ/L)f(xⱼ−xᵢ) over i ≠ j divided by L converges in L² as L → ∞ to ∫ f(u)(1−S(u)²) du. No grid or rate is required. The Lean L² representative agrees almost surely with the sum for each sufficiently large L.
* **C2.** With a third moment, grid support, agreement at 2 and 3 and ergodicity for all real translations, simplicity holds almost surely. Neither a fourth moment nor the fourth correlation is a premise.
* **P1.** There exists a stationary unit-intensity grid example with at most two occurrences per site, one-point intensity, agreement through order 3 and factorial mass 1/16 at zero. It fails almost-sure simplicity. The claim requires positive probability of nonsimplicity. It does not require collisions in almost every sample.

### Arithmetic

All arithmetic conclusions below assume RH. Only T3 and T3-ESH additionally require the density-one gap premise. Count each zero by analytic multiplicity. Use φ(t) = t log|t|/(2π) and write yᵢ = φ(γᵢ). For A and D, anchor 0 < yᵢ ≤ V, allow all positive physical ordinates as partners, require different labels and divide the ordered count by V. The A window is |yᵢ−yⱼ| ≤ d. The D window is |yᵢ−yⱼ| ≤ M and ρ(yᵢ−yⱼ) ≥ r. Different labels at the same location contribute to A.

* **L3.** For each fixed n ≥ 2 and strict test F as above, average the factorial sum on all signed unfolded ordinates shifted by −u over 0 ≤ u ≤ V, with divisor V. The limit as V → ∞ is the sine determinant integral. At n = 1 this holds for every Schwartz test. The all-orders statement is qualitative.
* **C1-real.** For every real 0 < d < 1/2 and ε > 0 take M = max(1,(400000000/ε)⁴), r = min(1/M,(1/2−d)/2). There exists a real V₀ such that for all real V ≥ V₀, A_d(V) ≥ ε implies D(M,r;V) ≥ M⁻² and D(2M,r/2;V) ≥ M⁻². Both right sides use the original M. The existential theorem permits dependence on d and ε.
* **C1-seq.** Along any sequence Vₗ → ∞ on which D(M,r;Vₗ) → 0 for every fixed M,r > 0, A_d(Vₗ) → 0 for each fixed 0 < d < 1/2.
* **C1-rate and C1-rate-safe.** Let 2 ≤ n ≤ 4, q ∈ ℚⁿ, D,m positive integers and ∑ᵢ (|qᵢ| + 1/D) < 2. For every real T ≥ N(n,q,D,m), every strict Schwartz representative G(x) = ∏ᵢ exp(2πi qᵢ xᵢ) χ(xᵢ/D) has absolute error at most 1/m against the sine integral. The statistic averages the factorial sum on signed zeros at (γᵢ−s) log T/(2π), T ≤ s ≤ 2T, with divisor T. This is a finite-height dyadic estimate used in transfer. It does not supply rates for arbitrary orders in L3.
* **C1-height and C1-height-safe.** For every positive rational ε, one natural H(ε) suffices for both C1-real bounds simultaneously, for all real V ≥ H(ε) and all real d in (0,1/2). A separate value of d is never supplied to the algorithm.
* **T3.** List the positive unfolded ordinates with repetitions. For each fixed τ > 0 assume the count of i with 0 < yᵢ ≤ V and ρ(yᵢ₊₁−yᵢ) ≥ τ is o(V). Then A_d(V) → 0 for each fixed 0 < d < 1/2. For any 0 < Δ ≤ 1/2 and M ≥ 1, P₀(T) → 1. P₀ counts ordered pairs including the diagonal, both heights in (T/log²T,T], with signed normalized difference z = (γⱼ−γᵢ) log T/(2π) in (−Δ/2,Δ/2] and |z| ≤ M, divided by φ(T). The implementation also obtains vanishing distinct-label pair density for each fixed absolute physical cutoff in (0,1/2), including zero separation.
* **T3-ESH.** Under the same two premises, the number of simple zeros divided by N(T) tends to one. For all positive heights up to T, divide the ordered count with 0 < |γᵢ−γⱼ| log T/(2π) ≤ ℓ by N(T). The limit as ℓ ↓ 0 of its limsup as T → ∞ is zero. A density-one conclusion allows a zero-density exceptional set.

### Computable witnesses

The two equivalences are `Work2.W16.Effective.accuracy_iff` and `Work2.W16.Effective.uniform_iff` in `W16EffectiveMatch.lean:42,55`. They hold for arbitrary proposed functions before instantiation. The following equations are unconditional.

| Program | Original | Safe reference | Equality |
|---|---|---|---|
| N | `Work2.Arithmetic.CountBridge.effectiveTensorModulus` at `W15Code.lean:28` | `Work2.Arithmetic.CountBridge.effectiveTensorModulusSafe` at `W16SafeN.lean:75` | `Work2.Arithmetic.CountBridge.effectiveTensorModulusSafe_eq` at line 80 proves equality of functions |
| H | `Work2.Arithmetic.CountBridge.effectiveV0` at `W15Code.lean:33` | `Work2.Arithmetic.CountBridge.effectiveV0Safe` at `W16SafeV.lean:46` | `Work2.Arithmetic.CountBridge.effectiveV0Safe_eq` at line 49 holds for every rational input |

The transitive axiom list for these declarations is the same as for the principal results. This logical list does not describe the proof-erased executable path. The original and safe functions have distinct implementations. The height guarantee for positive ε and the full-domain equality have different quantifiers.

## How the v1.0.1 table is to be read

The two tables at the end of the supplement give the human-facing index. N in the program table means N_rate, and H(ε) in the height row means V₀(ε). The calligraphic H(u) in §5.2 is only the first-order normalization floor. Compare S1 and S2 with the two C1-rate and the two C1-height rows respectively. The correspondence includes the four W16 target comparisons. The implementation is reached by the comparison proof. No converse dependency on that proof is needed.

* For T1, L1, L2, C2 and P1 the inputs are occurrence sums, exact band constraints, local moments, stationarity and the specific probability assumptions in the table. T2 uses the robust seven-condition argument and the certified finite tests. The pair measure of T1 restores the identical-label diagonal. T2 counts different labels.
* For L3 the project uses the concrete RH bridge, the signed explicit formula, the prime and determinant computations and weighted approximation. C1-real and C1-seq use the periodic transfer. The rational route additionally needs the numerical strip and count bounds and the eighth moment in the input matrix. The V₀ algorithm takes no real d.
* For T3 the independent formal conclusion and the ESH comparison include the spacing premise in addition to RH. The GLSS equal-height argument in the article uses the full-pair estimate. The three native-only AH-Pairs results and four other entries outside the selected graph are identified individually in INDEPENDENT_EXPORT_COVERAGE.md.

Analytic inputs and their coverage are listed in ANALYTIC_INPUT_DEPENDENCIES.csv. PROJECT_PATHS.csv gives a recorded route for every positive matrix entry. Theorem names in supplementary prose are abbreviated. THEOREM_INDEX.tsv resolves the fully qualified names of the indexed statements. This revision does not enlarge the W17 export.
