import OMAStatements.S_mo_488646

namespace OMA.P_mo_488646

open Matrix

/-- The column picked by each row: row `k` reads the matrix entry `X i j` stored at `vec` index
`(j, i)`, namely `X 0 1`, `X 1 0` and `X 1 1`; the entry `X 0 0` is never read. -/
def tau : Fin 3 → Fin 2 × Fin 2 := ![(1, 0), (0, 1), (1, 1)]

/-- A `3 × 4` selection matrix of full row rank whose kernel is spanned by `vec E₀₀`. -/
noncomputable def Asel : Matrix (Fin 3) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun k p => if p = tau k then 1 else 0

/-- Its right inverse. -/
noncomputable def Bsel : Matrix (Fin 2 × Fin 2) (Fin 3) ℝ :=
  Matrix.of fun p k => if p = tau k then 1 else 0

/-- The target vector, which lies in the closure but not in the image of the rank-one cone. -/
noncomputable def ysel : Fin 3 → ℝ := ![1, 1, 0]

lemma Asel_mul_Bsel : Asel * Bsel = 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [Asel, Bsel, tau, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma Asel_rank : Asel.rank = 3 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height Asel
  · have h := Matrix.rank_mul_le_left Asel Bsel
    rw [Asel_mul_Bsel, Matrix.rank_one] at h
    simpa using h

lemma mulVec_Asel (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Asel *ᵥ X.vec = ![X 0 1, X 1 0, X 1 1] := by
  funext k
  fin_cases k <;>
    simp [Asel, tau, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma loss_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    OMA.S_mo_488646.loss Asel ysel X = (1 - X 0 1) ^ 2 + (1 - X 1 0) ^ 2 + (X 1 1) ^ 2 := by
  simp [OMA.S_mo_488646.loss, mulVec_Asel, ysel, Fin.sum_univ_three]

/-- A rank-one matrix has vanishing determinant (here in size `2`). -/
lemma det_eq_zero_of_rank_one (X : Matrix (Fin 2) (Fin 2) ℝ) (h : X.rank = 1) : X.det = 0 := by
  by_contra hd
  have hu : IsUnit X := (Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_iff_ne_zero.mpr hd)
  have := Matrix.rank_of_isUnit X hu
  rw [h] at this
  simp at this

/-- The near-minimizers `[[1/ε, 1], [1, ε]]` have rank exactly one. -/
lemma rank_Y (e : ℝ) (_he : e ≠ 0) :
    (Matrix.vecMulVec ![1, e] ![1 / e, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
  -- a nonzero `1 × 1` minor gives rank at least one
  set Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec ![1, e] ![1 / e, 1] with hY
  let P : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j => if j = 0 then 1 else 0
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 1 then 1 else 0
  have hPQ : P * (Y * Q) = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp [P, Q, hY, Matrix.mul_apply]
  have h1 := Matrix.rank_mul_le_right P (Y * Q)
  have h2 := Matrix.rank_mul_le_left Y Q
  rw [hPQ, Matrix.rank_one] at h1
  simp only [Fintype.card_fin] at h1
  omega

lemma loss_Y (e : ℝ) (he : e ≠ 0) :
    OMA.S_mo_488646.loss Asel ysel (Matrix.vecMulVec ![1, e] ![1 / e, 1]) = e ^ 2 := by
  rw [loss_eq]
  simp [Matrix.vecMulVec_apply, he]

end OMA.P_mo_488646

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488646.main) := by
  intro h
  obtain ⟨X, hX1, hmin⟩ := h 2 3 (by norm_num) (by norm_num) OMA.P_mo_488646.Asel
    OMA.P_mo_488646.Asel_rank OMA.P_mo_488646.ysel
  have hdet := OMA.P_mo_488646.det_eq_zero_of_rank_one X hX1
  rw [Matrix.det_fin_two] at hdet
  have hL := OMA.P_mo_488646.loss_eq X
  set L := OMA.S_mo_488646.loss OMA.P_mo_488646.Asel OMA.P_mo_488646.ysel X with hLdef
  -- the loss of any rank-one matrix is positive
  have hLpos : 0 < L := by
    rw [hL]
    by_contra hle
    have hle' : (1 - X 0 1) ^ 2 + (1 - X 1 0) ^ 2 + X 1 1 ^ 2 ≤ 0 := not_lt.mp hle
    have h01 : X 0 1 = 1 := by
      nlinarith [sq_nonneg (1 - X 0 1), sq_nonneg (1 - X 1 0), sq_nonneg (X 1 1)]
    have h10 : X 1 0 = 1 := by
      nlinarith [sq_nonneg (1 - X 0 1), sq_nonneg (1 - X 1 0), sq_nonneg (X 1 1)]
    have h11 : X 1 1 = 0 := by
      nlinarith [sq_nonneg (1 - X 0 1), sq_nonneg (1 - X 1 0), sq_nonneg (X 1 1)]
    rw [h01, h10, h11] at hdet
    norm_num at hdet
  -- a rank-one matrix with strictly smaller loss
  set e : ℝ := L / (L + 1) with hedef
  have he0 : 0 < e := by positivity
  have he1 : e < 1 := by rw [hedef, div_lt_one (by linarith)]; linarith
  have heL : e < L := by
    rw [hedef, div_lt_iff₀ (by linarith)]; nlinarith
  have hY := hmin _ (OMA.P_mo_488646.rank_Y e he0.ne')
  rw [OMA.P_mo_488646.loss_Y e he0.ne'] at hY
  nlinarith
