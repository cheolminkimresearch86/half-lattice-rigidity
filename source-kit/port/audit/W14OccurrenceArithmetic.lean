module

public import Work2.W13SineOrderCycles
public import Work2.W13OccurrenceFinal
public import W14Subsequence
public import W14Spacing
public import W14Annulus

@[expose] public section

/-! Focused type and transitive axiom audit of occurrence inversion and
arithmetic conclusions. -/
set_option pp.proofs true
set_option pp.universes true

-- W13SineOrderCycles
#check Work2.Arithmetic.formPerm_order_cycle
#print axioms Work2.Arithmetic.formPerm_order_cycle
#check Work2.Arithmetic.formPerm_order_apply
#print axioms Work2.Arithmetic.formPerm_order_apply
#check Work2.Arithmetic.formPerm_order_sign
#print axioms Work2.Arithmetic.formPerm_order_sign
#check Work2.Arithmetic.sum_cycles_eq_orders
#print axioms Work2.Arithmetic.sum_cycles_eq_orders
#check Work2.Arithmetic.signed_cycle_order_sum
#print axioms Work2.Arithmetic.signed_cycle_order_sum

-- W13Occurrence
#check Work2.Arithmetic.occurrence_product_hasSum
#print axioms Work2.Arithmetic.occurrence_product_hasSum
#check Work2.Arithmetic.ordinary_occurrence_partition
#print axioms Work2.Arithmetic.ordinary_occurrence_partition
#check Work2.Arithmetic.physicalFactorial
#print axioms Work2.Arithmetic.physicalFactorial
#check Work2.Arithmetic.physicalDiagonal
#print axioms Work2.Arithmetic.physicalDiagonal
#check Work2.Arithmetic.physical_ordinary_partition
#print axioms Work2.Arithmetic.physical_ordinary_partition
#check Work2.Arithmetic.occBotEquiv
#print axioms Work2.Arithmetic.occBotEquiv
#check Work2.Arithmetic.physicalDiagonal_bot
#print axioms Work2.Arithmetic.physicalDiagonal_bot
#check Work2.Arithmetic.occurrence_quotient_lt
#print axioms Work2.Arithmetic.occurrence_quotient_lt

-- W13OccurrenceReference
#check Work2.Arithmetic.sineFactorialValue
#print axioms Work2.Arithmetic.sineFactorialValue
#check Work2.Arithmetic.sineDiagonalValue
#print axioms Work2.Arithmetic.sineDiagonalValue
#check Work2.Arithmetic.sineDiagonalValue_sum
#print axioms Work2.Arithmetic.sineDiagonalValue_sum
#check Work2.Arithmetic.sineDiagonalValue_bot
#print axioms Work2.Arithmetic.sineDiagonalValue_bot
#check Work2.Arithmetic.sineFactorialValue_eq_sineTest
#print axioms Work2.Arithmetic.sineFactorialValue_eq_sineTest
#check Work2.Arithmetic.physicalFactorial_eq_tuple
#print axioms Work2.Arithmetic.physicalFactorial_eq_tuple
#check Work2.Arithmetic.physical_sine_collapse
#print axioms Work2.Arithmetic.physical_sine_collapse

-- W13OccurrenceLimit
#check Work2.Arithmetic.dyadicHasLimit
#print axioms Work2.Arithmetic.dyadicHasLimit
#check Work2.Arithmetic.physicalOrdinaryConverges
#print axioms Work2.Arithmetic.physicalOrdinaryConverges
#check Work2.Arithmetic.physical_factorial_of_ordinary
#print axioms Work2.Arithmetic.physical_factorial_of_ordinary
#check Work2.Arithmetic.physical_tensor_of_ordinary
#print axioms Work2.Arithmetic.physical_tensor_of_ordinary

-- W13OccurrenceFinal
#check Work2.Arithmetic.physical_ordinary_diagram_limit
#print axioms Work2.Arithmetic.physical_ordinary_diagram_limit
#check Work2.Arithmetic.physical_tensor_limit
#print axioms Work2.Arithmetic.physical_tensor_limit

-- W14Arithmetic
#check Work2.Arithmetic.lemma_three
#print axioms Work2.Arithmetic.lemma_three
#check Work2.Arithmetic.lemma_three_all
#print axioms Work2.Arithmetic.lemma_three_all
#check Work2.Arithmetic.actual_signed_two_to_four
#print axioms Work2.Arithmetic.actual_signed_two_to_four
#check Work2.Arithmetic.arithmetic_corollary_one
#print axioms Work2.Arithmetic.arithmetic_corollary_one
#check Work2.Arithmetic.theorem_three
#print axioms Work2.Arithmetic.theorem_three
#check Work2.Arithmetic.exceptional_gap
#print axioms Work2.Arithmetic.exceptional_gap

-- W14Subsequence
#check Work2.Arithmetic.arithmetic_subsequence
#print axioms Work2.Arithmetic.arithmetic_subsequence
#check Work2.Arithmetic.actual_ordinary_AH_gap
#print axioms Work2.Arithmetic.actual_ordinary_AH_gap
#check Work2.Arithmetic.actual_strong_AH_gap
#print axioms Work2.Arithmetic.actual_strong_AH_gap
#check Work2.Arithmetic.actual_ordinary_AH_consequences
#print axioms Work2.Arithmetic.actual_ordinary_AH_consequences

-- W14Spacing
#check Work2.Arithmetic.positiveGapPairs
#print axioms Work2.Arithmetic.positiveGapPairs
#check Work2.Arithmetic.positiveGapPairs_le
#print axioms Work2.Arithmetic.positiveGapPairs_le
#check Work2.Arithmetic.positive_gap_density
#print axioms Work2.Arithmetic.positive_gap_density
#check Work2.Arithmetic.vanishing_spacing_cutoff
#print axioms Work2.Arithmetic.vanishing_spacing_cutoff
#check Work2.Arithmetic.theorem_three_esh
#print axioms Work2.Arithmetic.theorem_three_esh

-- W14Annulus
#check Work2.Arithmetic.annulus_half_distance
#print axioms Work2.Arithmetic.annulus_half_distance
#check Work2.Arithmetic.full_annulus_bound
#print axioms Work2.Arithmetic.full_annulus_bound
#check Work2.Arithmetic.actual_annulus_bound
#print axioms Work2.Arithmetic.actual_annulus_bound
#check Work2.Arithmetic.exceptional_gap_of_full_short
#print axioms Work2.Arithmetic.exceptional_gap_of_full_short
