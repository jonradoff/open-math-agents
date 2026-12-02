import OMAStatements.S_mo_209974

open Filter Topology

namespace OMA.P209974

theorem row_half (k : ℕ) : OMA.S_mo_209974.row k (1/2 : ℂ) = 1 := by
  unfold OMA.S_mo_209974.row
  have h : ∑ j ∈ Finset.range (k+1), (k.choose j : ℂ) * (1/2 : ℂ)^j = (1/2 + 1 : ℂ)^k := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow]
    ring
  rw [h, ← mul_pow]
  norm_num

theorem norm_two_thirds : ‖(2/3 : ℂ)‖ < 1 := by
  rw [norm_div]
  norm_num

end OMA.P209974

theorem OMA.solution : type_of% @OMA.S_mo_209974.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    simp only [pow_zero, mul_one]
    have h := hasSum_geometric_of_norm_lt_one OMA.P209974.norm_two_thirds
    have h3 : (1 - 2/3 : ℂ)⁻¹ = 3 := by norm_num
    rw [h3] at h
    exact h
  · intro z hz
    exact hasSum_geometric_of_norm_lt_one hz
  · intro z hz
    have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    exact (analyticAt_const.sub analyticAt_id).inv h1
  · intro hs
    have h := hs.tendsto_atTop_zero
    simp only [OMA.P209974.row_half] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
