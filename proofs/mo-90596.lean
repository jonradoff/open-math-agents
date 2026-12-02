import OMAStatements.S_mo_90596

namespace OMA.P_mo_90596

open OMA.S_mo_90596

/-- The candidate completion: its value depends only on how many coordinates are `none`. -/
def canon {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I) : Arr (Option I)
  | some i, some j, some k => a i j k
  | some i, some j, none => u Ω a i j
  | some i, none, some k => u Ω a i k
  | none, some j, some k => u Ω a j k
  | some i, none, none => v Ω a i
  | none, some j, none => v Ω a j
  | none, none, some k => v Ω a k
  | none, none, none => w Ω a

/-- Every completion is the candidate one (margin elimination). -/
theorem extends_eq {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I)
    (b : Arr (Option I)) (h : Extends Ω a b) : b = canon Ω a := by
  obtain ⟨⟨⟨s1, s2⟩, _, hm⟩, ha⟩ := h
  have e1 : ∀ i j, b (some i) (some j) none = u Ω a i j := by
    intro i j
    have h1 := hm (some i) (some j)
    rw [Fintype.sum_option] at h1
    simp only [ha] at h1
    unfold u
    linarith
  have e2 : ∀ i, b (some i) none none = v Ω a i := by
    intro i
    have h1 := hm (some i) none
    rw [Fintype.sum_option] at h1
    have hh : ∀ k, b (some i) none (some k) = u Ω a i k :=
      fun k => (s2 _ _ _).trans (e1 i k)
    simp only [hh] at h1
    unfold v
    linarith
  have e3 : b none none none = w Ω a := by
    have h1 := hm none none
    rw [Fintype.sum_option] at h1
    have hh : ∀ k, b none none (some k) = v Ω a k :=
      fun k => ((s2 _ _ _).trans (s1 _ _ _)).trans (e2 k)
    simp only [hh] at h1
    unfold w
    linarith
  funext x y z
  rcases x with _ | i <;> rcases y with _ | j <;> rcases z with _ | k
  · exact e3
  · exact ((s2 _ _ _).trans (s1 _ _ _)).trans (e2 k)
  · exact (s1 _ _ _).trans (e2 j)
  · exact ((s1 _ _ _).trans (s2 _ _ _)).trans (e1 j k)
  · exact e2 i
  · exact (s2 _ _ _).trans (e1 i k)
  · exact e1 i j
  · exact ha i j k

end OMA.P_mo_90596

theorem OMA.solution : type_of% @OMA.S_mo_90596.main := by
  intro I _ Ω a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hΩ, ⟨a1, a2⟩, ha, hu, hv, hw⟩
    have us : ∀ i j, OMA.S_mo_90596.u Ω a i j = OMA.S_mo_90596.u Ω a j i := by
      intro i j
      unfold OMA.S_mo_90596.u
      rw [hΩ (some i) (some j)]
      congr 1
      exact Finset.sum_congr rfl (fun k _ => a1 i j k)
    refine ⟨OMA.P_mo_90596.canon Ω a, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun i j k => rfl⟩⟩
    · intro x y z
      rcases x with _ | i <;> rcases y with _ | j <;> rcases z with _ | k
      all_goals first | rfl | exact a1 i j k | exact us i j
    · intro x y z
      rcases x with _ | i <;> rcases y with _ | j <;> rcases z with _ | k
      all_goals first | rfl | exact a2 i j k | exact us j k
    · intro x y z
      rcases x with _ | i <;> rcases y with _ | j <;> rcases z with _ | k
      all_goals first | exact hw | exact hv _ | exact hu _ _ | exact ha _ _ _
    · intro x y
      rcases x with _ | i <;> rcases y with _ | j
      · rw [Fintype.sum_option]
        show OMA.S_mo_90596.w Ω a + ∑ k, OMA.S_mo_90596.v Ω a k = Ω none none
        unfold OMA.S_mo_90596.w
        ring
      · rw [Fintype.sum_option]
        show OMA.S_mo_90596.v Ω a j + ∑ k, OMA.S_mo_90596.u Ω a j k = Ω none (some j)
        unfold OMA.S_mo_90596.v
        rw [hΩ]
        ring
      · rw [Fintype.sum_option]
        show OMA.S_mo_90596.v Ω a i + ∑ k, OMA.S_mo_90596.u Ω a i k = Ω (some i) none
        unfold OMA.S_mo_90596.v
        ring
      · rw [Fintype.sum_option]
        show OMA.S_mo_90596.u Ω a i j + ∑ k, a i j k = Ω (some i) (some j)
        unfold OMA.S_mo_90596.u
        ring
  · rintro ⟨b, hb⟩
    have heq := OMA.P_mo_90596.extends_eq Ω a b hb
    obtain ⟨⟨⟨s1, s2⟩, hbit, hm⟩, _⟩ := hb
    subst heq
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [← hm x y, ← hm y x]
      exact Finset.sum_congr rfl (fun k _ => s1 x y k)
    · intro i j k
      exact s1 (some i) (some j) (some k)
    · intro i j k
      exact s2 (some i) (some j) (some k)
    · intro i j k
      exact hbit (some i) (some j) (some k)
    · intro i j
      exact hbit (some i) (some j) none
    · intro i
      exact hbit (some i) none none
    · exact hbit none none none
  · intro b c hb hc
    rw [OMA.P_mo_90596.extends_eq Ω a b hb, OMA.P_mo_90596.extends_eq Ω a c hc]
