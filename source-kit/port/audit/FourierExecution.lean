module

public import Work2.W14ProbeDecay
public import Work2.W14ProbeMargin

@[expose] public section

/-! Execution smoke test. No proof depends on the evaluator or these results.
Use two rational input scales and check the integer/rational computations
for all seventeen tags without displaying the very large bounds. -/
open Work2.W8

def executeProbeBounds (t : ℚ) : ℕ × Bool × Bool :=
  (certificateTags.length,
   certificateTags.all (fun i => decide (0 < rationalProbeK t i)),
   certificateTags.all (fun i => decide (0 < rationalProbeMargin t i)))

#eval executeProbeBounds (1/16)
#eval executeProbeBounds (1/100)
#print axioms Work2.W8.rationalProbe_decay
#print axioms Work2.W8.rationalProbe_margin
