# Manuscript alignment of the seven supplementary results

**Finding.** The seven source statements support their assigned roles in v1.0.1. The ordinary AH-Pairs application retains RH. The counting arguments below translate the four limits in the Lean conclusion into the equal-height and one-sided formulations of essential simplicity. No change to a mathematical statement or to either frozen source is indicated by this comparison.

This is a reading of the v1.0.1 TeX, W17 definitions, proof bodies and recorded types. It is separate from checker acceptance. The comparison uses the definitions of BGST and GLSS as given in the frozen manuscript and the W18-R records `AH_PAIRS_HYPOTHESIS_COMPARISON.md` and `ESH_DEFINITION_ALIGNMENT.md`. The definitions were also spot-checked against [BGST, Section 1, equations (1.2)–(1.3) and Strong AH-Pairs](https://arxiv.org/pdf/2508.10857) and [GLSS, Section 1, (1.7), ES1 and ES2](https://arxiv.org/pdf/2507.06823). This limited check concerns the hypotheses and counting conventions only.

| Declaration in Work2.Arithmetic | v1.0.1 manuscript.tex lines | Mathematical role |
|---|---|---|
| actual_ordinary_AH_gap | 114–118, 386–395 | Ordinary AH-Pairs on physical heights gives the density condition on unfolded gaps. |
| actual_strong_AH_gap | 128, 386–392 | The strong condition implies the ordinary condition and thus the gap condition. |
| actual_ordinary_AH_consequences | 121–128, 394–443 | Theorem 3 applied under ordinary AH-Pairs, including the bounds needed for ES1 and ES2. |
| actual_annulus_bound | 87–95, 112 | Near-zero annulus inclusion after Corollary 1. |
| exceptional_gap | 128, 384, 415–424 | Positive upper nonsimple fraction forces positive upper density of exceptional gaps at a fixed tolerance. |
| exceptional_gap_of_full_short | 373–384 | The same conclusion from positive upper short-pair density at a fixed radius. |
| vanishing_spacing_cutoff | 426–437 | A moving cutoff in the two-sided positive-spacing bound gives the one-sided ES2 estimate. |

Line ranges in Lean below refer to `port/Work2/` for W10 and earlier and `external-checks/` for W12–W16. The supplement, lines 1060–1070 and 1142–1148, describes the earlier 75-root comparison scope and distinguishes the full-pair deduction from the independent ESH target.

## Occurrences and coordinates

Let L(T) = log(T)/(2π) and φ(t) = t log(t)/(2π). Each positive height t on the critical line has m(t) labels indexed from zero to m(t) − 1, where m(t) is the analytic order of the zeta function. RH identifies all positive nontrivial zero ordinates with this model. See `ZetaOccurrences.lean` lines 23, 43–61 and 82–89.

The sequence used in the gap condition enumerates t > 1, exactly the positive unfolded coordinates, in lexicographic order of height and index. See `W10ZetaOrder.lean` lines 18–29 and 75–104. The lower height bound for AH-Pairs eventually exceeds one by `W10Bin.lean` lines 14–25. For the full counts the separate low labels 0 < t ≤ 1 are retained by `ArithmeticPhysicalBase.lean` lines 15–22 and `W10FullHeight.lean` lines 17–39 and 90–101. No assumption about the absence of such low zeros is required.

For an unfolded anchor 0 < yᵢ ≤ V, partners have any positive physical height, including heights above the anchor cutoff. The restriction i ≠ j concerns labels. Distinct labels at a common ordinate remain in the short count. The short and defect statistics divide by V. These conventions follow from `W10Gaps.lean` lines 66–84 and `W9FullCorollary.lean` lines 19–29. The exceptional count Bτ(V) tests the left endpoint, even if the next label is above V. The predicate is distance **at least** τ from the half-integers. GapCondition means Bτ(V)/V → 0 for every fixed real τ > 0, by `W10Limits.lean` line 14 and `W10Arithmetic.lean` lines 79–80. Zero gaps are allowed. The repeated sequence in manuscript line 118 explains why this condition alone cannot preclude coincidences.

## From strong to ordinary AH-Pairs and then to gaps

`W10AHPairs.lean` lines 14–28 quantify one error function R before the window size. It is eventually positive and eventually nonincreasing. For each fixed real M > 0, a constant C ≥ 0 and a sufficiently large threshold are uniform over **all** ordered indices i,j in the height window T/log²T < γᵢ,γⱼ ≤ T. Equal labels are allowed here. The integer k may depend on the pair and T. Put z = (γⱼ − γᵢ)L(T). In either case the approximation is

    |z − k/2| ≤ (|k| + 1) C R(T).

* Ordinary AH-Pairs requires R(T) → 0 and tests |z| ≤ M.
* Strong AH-Pairs requires R(T) log T → 0 and tests |γⱼ − γᵢ| ≤ M. The witness also satisfies |k| ≤ C log T.

The asymptotic reading of “decreasing” in the manuscript is nonincreasing on a tail. The ordinary proof in fact needs only the tail estimates and convergence. For a fixed normalized M, eventually log T > 2πM, so the strong physical window of size 1 suffices. Also R(T) = (R(T) log T)/log T eventually tends to zero. Dropping the extra k bound gives the ordinary witness. This is `ordinary_of_strong` at lines 30–51, with no assertion of strict separation.

The prose uses a dyadic block and cutoff 4H. The proof in `W10AHWindow.lean` lines 18–21 and `W10AHPairs.lean` lines 53–102 chooses cutoff 4t for each large anchor t = γᵢ. Both give a uniform tail estimate. Fix M,τ > 0 and put L = M+1. Whenever |φ(u) − φ(t)| ≤ M and u ≥ 1, both heights eventually lie in the AH window at 4t. The physical normalized difference x there differs from φ(u) − φ(t) by less than min(1,τ/2). Thus |x| ≤ L. If e = C R(4t) ≤ 1/4 then

    |k|/2 ≤ L + (|k|+1)e,     hence |k| ≤ 4L+1.

Taking e < τ/[2(4L+2)] makes the distance of the unfolded difference from k/2 strictly less than τ. At bounded anchors only finitely many such pairs remain. The contribution of low partners is also bounded by `W9FullCorollary.lean` lines 35–55. Long consecutive gaps contribute at most V/M + 1 by disjoint interiors and one possible crossing. The short exceptional ones are defect pairs. Division by V and then arbitrarily large M gives GapCondition. See `W10AH.lean` lines 17–38 and 70–126. The local proof needs only the high-label pairs. It establishes the gap limit directly.

## Four limits, ES1 and ES2

`actual_ordinary_AH_consequences` returns the following, in order, for real variables tending to positive infinity.

1. For each 0 < d < 1/2, A_d(V) → 0.
2. For every M ≥ 1 and 0 < Δ ≤ 1/2, P₀(T) → 1. The two physical heights lie in (T/log²T,T], |z| ≤ M and −Δ/2 < z ≤ Δ/2. This signed central bin includes the identical label. Its divisor is φ(T). See `W10Bin.lean` lines 54–64.
3. The fraction of analytically simple occurrences among N(T) = fullCount(h,T) tends to one.
4. For every fixed 0 < ℓ < 1/2, fullPairs(h,T,ℓ)/N(T) → 0. This count uses both heights in (0,T], both orientations and distinct labels with |γⱼ − γᵢ| L(T) ≤ ℓ. Equal heights are included. See `W10Height.lean` lines 76–83 and `W10FullHeight.lean` lines 24–39.

The last two limits use the full height window. The second uses the restricted window. Their denominators are asymptotically equivalent by `full_intensity`, `W10FullHeight.lean` lines 83–88.

**ES1.** At a height γ with total multiplicity Mγ there are Mγ(Mγ−1) ordered pairs of different labels at that height. Thus, for any fixed admissible ℓ and T > 1,

    0 ≤ N(T) − N_simple(T) ≤ Σγ Mγ(Mγ−1)
      = N⊛(T) − N(T) ≤ fullPairs(h,T,ℓ).

Here RH ensures a single zero location at each occupied height, so N⊛(T) = Σγ Mγ² equals N∗(T) = Σρ mρ². The latter sum runs over distinct zero locations. The identity between these two quadratic counts need not hold off RH. The fourth limit and N(T) ∼ T L(T) now give ES1. The manuscript obtains the same estimate via A_d(φ(T)), allowing a bounded initial segment. The third limit by itself would not bound the quadratic defect.

**ES2.** The definition `positiveGapPairs` in `W14Spacing.lean` lines 14–22 retains the two orientations and imposes a strictly positive lower endpoint. For any real f tending to zero, eventually f(T) ≤ 1/4. Hence for T sufficiently large

    0 ≤ positiveGapPairs(h,T,f(T)) ≤ fullPairs(h,T,1/4).

For f(T) > 0 the manuscript's positive signed count N(T,f(T)) is bounded by positiveGapPairs(h,T,f(T)). Dividing by N(T) and using its asymptotic gives N(T,f(T)) = o(T L(T)). This deduction needs no uniform limit in a family of fixed cutoffs. The Lean theorem applies even to f that changes sign.

The W16 specification `EssentialSimplicity` in `W16ArithmeticSpec.lean` lines 104–115 expresses the simple fraction and a two-sided positive-spacing iterated limit. The latter takes the upper limit in T before sending the cutoff to zero from above. Lines 117–124 define `Consequence`. The comparisons are in `W16ArithmeticMatch.lean` lines 96, 137 and 164–172. The ES1 counting inequality and the one-sided ES2 translation here are mathematical deductions from the stronger pair estimates. No extra formal declaration of a literal GLSS equivalence is asserted.

## Finite annulus and upper limits

For 0 < r < d < 1/2, V > 0, only r < |x| ≤ d remains in A_d(V) − A_r(V). Distance to zero exceeds r. Distance to each nonzero half-integer is at least 1/2 − d. This proves the inclusion at the positive tolerance min(r,1/2 − d), with the same divisor V. The zero gap cancels in the difference. No gap condition enters this estimate.

Both exceptional-gap results yield **some fixed** τ > 0 with limsup Bτ(V)/V > 0. Neither asserts convergence to a positive limit. In `exceptional_gap`, the premise uses multiplicity-weighted nonsimple fraction and physical height T. In `exceptional_gap_of_full_short`, it uses A_d(V) at a fixed unfolded radius. The upper limits are real-valued. Gap density is eventually nonnegative and bounded by the normalized anchor count, as checked in `W10Contrapositive.lean` lines 16–34. Boundedness of A_d on a tail under RH is also consistent with the independent estimates in `W9FullCorollary.lean` lines 107–116, which give the high-part bound 7 and an eventually subunit low-part remainder using the signed tests supplied by W14Arithmetic.lean and W14ActualCountTransfer.lean. The two contrapositive proofs need no assumption of a pre-existing positive limiting density.

These deductions establish neither AH-Pairs nor GapCondition for zeta. Density-one simplicity permits infinitely many nonsimple zeros of density zero. The extension to other fixed half-integer bins at the end of manuscript line 443 invokes an additional literature result and is outside the seven signatures.

## TeX fingerprints

```text
c44024544be10a89df8173116c23de1a8e891dc3949353b43c93e88e0c59e4c9  manuscript.tex
f41686d009540491964e92da9b23e5dfd531036bb275517612e982eddb4de094  supplementary_material.tex
```
