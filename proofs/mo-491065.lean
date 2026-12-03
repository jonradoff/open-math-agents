import OMAStatements.S_mo_491065

namespace OMA.P491065

open OMA.S_mo_491065

/-- The threshold of a context: the consequences of `G` are exactly the values at or above it.
Contexts containing the bottom value 0 prove everything; the contexts {3} and {2, 3} have
threshold 2; every other context (including the empty one) has threshold 1. -/
def thr (G : Finset Value) : Value :=
  if (0 : Value) ∈ G then 0 else if (3 : Value) ∈ G ∧ (1 : Value) ∉ G then 2 else 1

/-- The consequence relation given by the threshold table. -/
def cons : Consequence := fun G a => thr G ≤ a

theorem cons_rules : Rules cons := by
  unfold Rules cons
  decide +kernel

end OMA.P491065

open OMA.S_mo_491065 OMA.P491065 in
theorem OMA.solution : type_of% @OMA.S_mo_491065.main := by
  refine ⟨cons, cons_rules, ⟨∅, 3, 1, ?_, ?_⟩, ⟨3, 2, 1, ?_, ?_, ?_⟩⟩
  · unfold cons; decide +kernel
  · unfold cons; decide +kernel
  · unfold cons; decide +kernel
  · unfold cons; decide +kernel
  · unfold cons; decide +kernel
