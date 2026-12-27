import OMAStatements.S_mo_470949

/-!
mo-470949 (pending statement): sample the diagonal matrix with entries
`λᵢ = (i+1)^(-α) - [bitᵢ] εᵢ`, `εᵢ = ((i+1)^(-α) - (i+2)^(-α))/2`. Each `λᵢ` lies in
`((i+2)^(-α), (i+1)^(-α)]`, so the spectrum is strictly decreasing, and `(i+2)^(-α) ≥ (2(i+1))^(-α)`
gives the lower bound `2^(-α) (i+1)^(-α)`. Different bits give different diagonals.
-/

namespace Spec470949

/-- The gap `εᵢ = ((i+1)^(-α) - (i+2)^(-α))/2`. -/
noncomputable def eps (α : ℝ) (i : ℕ) : ℝ := (((i : ℝ) + 1) ^ (-α) - ((i : ℝ) + 2) ^ (-α)) / 2

/-- The sampled spectrum. -/
noncomputable def spec {n : ℕ} (α : ℝ) (bits : Fin n → Bool) (i : Fin n) : ℝ :=
  ((i.val : ℝ) + 1) ^ (-α) - (if bits i then eps α i.val else 0)

theorem rpow_lt (α : ℝ) (hα : 0 < α) (i : ℕ) : ((i : ℝ) + 2) ^ (-α) < ((i : ℝ) + 1) ^ (-α) :=
  Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)

theorem eps_pos (α : ℝ) (hα : 0 < α) (i : ℕ) : 0 < eps α i := by
  unfold eps
  have := rpow_lt α hα i
  linarith

theorem spec_gt (α : ℝ) (hα : 0 < α) {n : ℕ} (bits : Fin n → Bool) (i : Fin n) :
    ((i.val : ℝ) + 2) ^ (-α) < spec α bits i := by
  unfold spec
  have h1 := rpow_lt α hα i.val
  split_ifs
  · unfold eps
    linarith
  · linarith

theorem spec_le (α : ℝ) (hα : 0 < α) {n : ℕ} (bits : Fin n → Bool) (i : Fin n) :
    spec α bits i ≤ ((i.val : ℝ) + 1) ^ (-α) := by
  unfold spec
  have := eps_pos α hα i.val
  split_ifs <;> linarith

end Spec470949

open Spec470949 in
theorem OMA.solution : type_of% @OMA.S_mo_470949.main := by
  intro α hα n
  refine ⟨fun bits => Matrix.diagonal (spec α bits), spec α, ?_, ?_⟩
  · intro b b' h
    have hs : spec α b = spec α b' := Matrix.diagonal_injective h
    funext i
    have hi := congrFun hs i
    have he := eps_pos α hα i.val
    unfold spec at hi
    cases hb : b i <;> cases hb' : b' i
    · rfl
    · simp [hb, hb'] at hi
      linarith
    · simp [hb, hb'] at hi
      linarith
    · rfl
  · intro bits
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Matrix.PosSemidef.diagonal
      intro i
      have h1 := spec_gt α hα bits i
      have h2 : (0 : ℝ) < ((i.val : ℝ) + 2) ^ (-α) := by positivity
      simp only [Pi.zero_apply]
      linarith
    · intro i j hij
      have hij' : (i.val : ℝ) + 2 ≤ (j.val : ℝ) + 1 := by
        have : i.val < j.val := hij
        have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast this
        linarith
      have h1 := spec_le α hα bits j
      have h2 : ((j.val : ℝ) + 1) ^ (-α) ≤ ((i.val : ℝ) + 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hij' (by linarith)
      have h3 := spec_gt α hα bits i
      linarith
    · exact Matrix.charpoly_diagonal _
    · intro i
      refine ⟨?_, spec_le α hα bits i⟩
      have h1 := spec_gt α hα bits i
      have h2 : (2 : ℝ) ^ (-α) * ((i.val : ℝ) + 1) ^ (-α) ≤ ((i.val : ℝ) + 2) ^ (-α) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      linarith
