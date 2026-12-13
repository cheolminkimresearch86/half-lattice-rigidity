# The counts behind essential simplicity

Use GLSS [arXiv:2507.06823v1](https://arxiv.org/pdf/2507.06823v1), (1.2), (1.4), (1.7), ES1 and ES2. Write L=log T/(2π) and use 0<γ≤T. A zero means a point ρ of the complex plane. A label is one of the mρ occurrences of that point. Mγ sums mρ over distinct points at ordinate γ.

| Count | Sum over distinct objects | What it counts |
|---|---|---|
| N | Σρ mρ | Occurrences |
| N* | Σρ mρ² | Ordered pairs at the same zero, identical label included |
| N⊛ | Σγ Mγ² | Ordered pairs at one height, identical label included |
| N(T,λ) | Positive signed differences at most λ/L | One orientation, both heights in (0,T], equal heights excluded |

The difference N⊛−N* is the sum of cross products mρmρ′ over distinct points at the same ordinate. It is nonnegative and vanishes under RH. Without RH, replacing one count by the other needs justification. The quadratic defect N*−N equals Σ mρ(mρ−1), which dominates the number of nonsimple occurrences. The density of simple occurrences alone gives no general upper estimate for the quadratic defect.

**ES1.** Under RH and the density-one gap condition, apply the full short-pair estimate of Theorem 3 at V=φ(T), with any fixed 0<d<1/2. Repetitions of a label are excluded, while all ordered pairs of distinct labels at a common ordinate are retained. Up to a bounded initial segment this dominates N⊛−N. Hence N⊛=TL+o(TL) by N∼TL. Under RH this is equivalent to Σ mρ(mρ−1)=o(N). The simple fraction tends to one as a consequence.

**ES2.** Fix 0<λ<d. On the increasing range of φ the mean value theorem bounds the transformed distance by (1+1/log T)λ<d for large T. A bounded initial range contributes O(1). This controls the GLSS positive count even though the Work 2 short-pair statistic is two-sided and its second index may be outside the anchor interval. Any positive λ₀(T)→0 is eventually below λ. Thus N(T,λ₀)=o(TL). No interchange of an uncontrolled pair of limits is required.

The formal target `Work2.W16.Arith.EssentialSimplicity` expresses the simple fraction and the small positive-spacing limit with both orientations. The equal-height conclusion in GLSS notation uses the stronger full-pair result `Work2.Arithmetic.theorem_three`. The printed argument in §6.3 explains the deduction. There is no claim that the name of the formal target on its own proves a literal equivalence with the published definition. The separate P₀ statistic has a truncated height range and a diagonal term.
