import OMAStatements.S_mo_126161

/-! The m·n lattice points with 1 ≤ x ≤ m and 1 ≤ y ≤ n satisfy
(2n+1)x + (2m+1)y ≤ (2n+1)m + (2m+1)n = 4mn + m + n < (2m+1)(2n+1). -/

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, ?_, ?_⟩
  · simp [Finset.card_product, Nat.card_Icc]
  · intro z hz
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    refine ⟨h1, h3, ?_⟩
    have a : (2*n+1)*z.1 ≤ (2*n+1)*m := Nat.mul_le_mul_left _ h2
    have b : (2*m+1)*z.2 ≤ (2*m+1)*n := Nat.mul_le_mul_left _ h4
    nlinarith
