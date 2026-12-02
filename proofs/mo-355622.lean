import OMAStatements.S_mo_355622

namespace Sol355622

/-- First rows of the four blocks of `H` (`h1 = h2 + d`, with every row of `d` in the plane `Sm`). -/
def h1 : Matrix (Fin 4) (Fin 4) ℝ := !![0, -2, -6, -9; 0, 3, 5, 8; 4, -2, 1, -1; 2, 6, 3, 4]

/-- Second rows of the four blocks of `H`. -/
def h2 : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, -1, -2; -2, 0, 1, 3; 3, -2, 2, 1; -1, 2, -2, -2]

/-- The inverse of `h2`. -/
def hinv : Matrix (Fin 4) (Fin 4) ℝ := !![-2, 0, 2, 3; 3, 1, -1, -2; 8, 1, -5, -9; -4, 0, 3, 5]

/-- Coordinates of the block differences in the basis `Sm`. -/
def Cm : Matrix (Fin 4) (Fin 2) ℝ := !![1, -2; 1, 1; 2, -1; 2, 1]

/-- A basis of the common transversal plane. -/
def Sm : Matrix (Fin 2) (Fin 4) ℝ := !![1, 1, 1, 1; 1, 2, 3, 4]

/-- `H` has four blocks of two rows; each block has rank two. -/
noncomputable def H : Matrix (Fin 4 × Fin 2) (Fin 4) ℝ :=
  Matrix.of fun p c => if p.2 = 0 then h1 p.1 c else h2 p.1 c

/-- Block-diagonal `W`: row `i` is `(1, -1)` on block `i` and zero elsewhere. -/
noncomputable def W : Matrix (Fin 4) (Fin 4 × Fin 2) ℝ :=
  Matrix.of fun i p => if i = p.1 then (if p.2 = 0 then 1 else -1) else 0

/-- A left inverse of `H`. -/
noncomputable def A : Matrix (Fin 4) (Fin 4 × Fin 2) ℝ :=
  Matrix.of fun c p => if p.2 = 1 then hinv c p.1 else 0

/-- A right inverse of `W`. -/
noncomputable def B : Matrix (Fin 4 × Fin 2) (Fin 4) ℝ :=
  Matrix.of fun p c => if p.1 = c ∧ p.2 = 0 then 1 else 0

theorem hinv_mul : hinv * h2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hinv, h2, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem A_mul_H : A * H = 1 := by
  have e : A * H = hinv * h2 := by
    ext c c'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [A, H]
  rw [e, hinv_mul]

theorem W_mul_B : W * B = 1 := by
  ext i c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
  fin_cases i <;> fin_cases c <;> simp [W, B]

theorem W_mul_H : W * H = Cm * Sm := by
  ext i c
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]
  fin_cases i <;> fin_cases c <;> simp [W, H, h1, h2, Cm, Sm] <;> norm_num

theorem rank_H : H.rank = 4 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width H
  · have h3 := Matrix.rank_mul_le_right A H
    rw [A_mul_H, Matrix.rank_one] at h3
    simpa using h3

theorem rank_W : W.rank = 4 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height W
  · have h3 := Matrix.rank_mul_le_left W B
    rw [W_mul_B, Matrix.rank_one] at h3
    simpa using h3

theorem rank_WH : (W * H).rank ≤ 2 := by
  rw [W_mul_H]
  calc (Cm * Sm).rank ≤ Sm.rank := Matrix.rank_mul_le_right _ _
    _ ≤ 2 := by simpa using Matrix.rank_le_card_height Sm

end Sol355622

open Sol355622 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355622.main) := by
  intro h
  have key := h 4 2 4 (by norm_num) (by norm_num) (by norm_num) H (by rw [rank_H]; rfl) W rank_W
    (by intro i j u hij; simp [W, hij])
  have e : ((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) / ((4 : ℕ) : ℝ) = 2 := by norm_num
  rw [e] at key
  have h3 : ((W * H).rank : ℝ) ≤ 2 := by exact_mod_cast rank_WH
  linarith
