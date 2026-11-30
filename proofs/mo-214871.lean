import OMAStatements.S_mo_214871

/-! The two squared norms |x + y|² and |x - y|² add up to 2(|x|² + |y|²) ≤ 4,
so one of them is at most 2. For x = (1,0), y = (0,1) both equal 2, so no
bound below 2 works. -/

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ hx hy
    by_contra h
    rw [not_or] at h
    have h1 := not_le.mp h.1
    have h2 := not_le.mp h.2
    have e : ((x₁+y₁)^2+(x₂+y₂)^2) + ((x₁-y₁)^2+(x₂-y₂)^2)
        = 2*(x₁^2+x₂^2) + 2*(y₁^2+y₂^2) := by ring
    linarith
  · intro m hm h
    rcases h with h | h
    · norm_num at h
      linarith
    · norm_num at h
      linarith
