import OMAStatements.S_mo_407148

open Filter
open scoped Topology

namespace OMA.P_mo_407148

open Real

/-- The rotating stiffness `M(t) = R(t) D R(t)ᵀ` with `D = !![1, -1; -1, 2]` and `R(t)` the
rotation by angle `t`. -/
noncomputable def Mrot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos t ^ 2 + 2 * cos t * sin t + 2 * sin t ^ 2, sin t ^ 2 - cos t ^ 2 - cos t * sin t;
     sin t ^ 2 - cos t ^ 2 - cos t * sin t, 2 * cos t ^ 2 - 2 * cos t * sin t + sin t ^ 2]

/-- The non-decaying solution `q(t) = (cos t, sin t)`. -/
noncomputable def qsol (t : ℝ) : Fin 2 → ℝ := ![cos t, sin t]

/-- Its velocity `p(t) = q'(t) = (-sin t, cos t)`. -/
noncomputable def psol (t : ℝ) : Fin 2 → ℝ := ![-sin t, cos t]

lemma Mrot_smooth : ∀ i j : Fin 2, ContDiff ℝ 1 (fun t => Mrot t i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Mrot] <;> fun_prop

lemma quadForm_Mrot (t : ℝ) (v : Fin 2 → ℝ) :
    OMA.S_mo_407148.quadForm (Mrot t) v =
      (cos t * v 0 + sin t * v 1) ^ 2
        - 2 * (cos t * v 0 + sin t * v 1) * (-sin t * v 0 + cos t * v 1)
        + 2 * (-sin t * v 0 + cos t * v 1) ^ 2 := by
  simp only [OMA.S_mo_407148.quadForm, Fin.sum_univ_two, Mrot, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  ring

lemma Mrot_pos : OMA.S_mo_407148.UniformlyPosDef (1 / 4) 3 Mrot := by
  refine ⟨by norm_num, by norm_num, fun t _ => ⟨?_, fun v => ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Mrot, Matrix.transpose_apply]
  · rw [quadForm_Mrot]
    have hcs : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
    have hsum : (∑ i : Fin 2, (v i) ^ 2) =
        (cos t * v 0 + sin t * v 1) ^ 2 + (-sin t * v 0 + cos t * v 1) ^ 2 := by
      rw [Fin.sum_univ_two]
      linear_combination (-(v 0) ^ 2 - (v 1) ^ 2) * hcs
    rw [hsum]
    set w1 := cos t * v 0 + sin t * v 1
    set w2 := -sin t * v 0 + cos t * v 1
    constructor
    · nlinarith [sq_nonneg (w1 - 4 / 3 * w2), sq_nonneg w2]
    · nlinarith [sq_nonneg (w1 + w2 / 2), sq_nonneg w2]

lemma sol : OMA.S_mo_407148.IsLTVSolution 1 Mrot qsol psol := by
  intro t _
  have hcs : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
  rw [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [qsol, psol] using hasDerivAt_cos t
  · have h : (-(1 : ℝ) * ∑ j : Fin 2, Mrot t 0 j * qsol t j - 1 * psol t 0) = -cos t := by
      simp only [Fin.sum_univ_two, Mrot, qsol, psol, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      linear_combination (-(cos t) - sin t) * hcs
    rw [h]
    have e : (fun s => psol s 0) = fun s => -sin s := by funext s; simp [psol]
    rw [e]
    exact (hasDerivAt_sin t).neg
  · simpa [qsol, psol] using hasDerivAt_sin t
  · have h : (-(1 : ℝ) * ∑ j : Fin 2, Mrot t 1 j * qsol t j - 1 * psol t 1) = -sin t := by
      simp only [Fin.sum_univ_two, Mrot, qsol, psol, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      linear_combination (cos t - sin t) * hcs
    rw [h]
    simpa [psol] using hasDerivAt_cos t

lemma not_tendsto : ¬ Tendsto qsol atTop (𝓝 0) := by
  intro h
  have h0 : Tendsto (fun t => qsol t 0) atTop (𝓝 0) := by
    have := ((continuous_apply (0 : Fin 2)).tendsto (0 : Fin 2 → ℝ)).comp h
    simp only [Pi.zero_apply] at this
    exact this
  have h1 : Tendsto (fun t => qsol t 1) atTop (𝓝 0) := by
    have := ((continuous_apply (1 : Fin 2)).tendsto (0 : Fin 2 → ℝ)).comp h
    simp only [Pi.zero_apply] at this
    exact this
  have hsum : Tendsto (fun t => qsol t 0 ^ 2 + qsol t 1 ^ 2) atTop (𝓝 (0 ^ 2 + 0 ^ 2)) :=
    (h0.pow 2).add (h1.pow 2)
  have hone : (fun t => qsol t 0 ^ 2 + qsol t 1 ^ 2) = fun _ => (1 : ℝ) := by
    funext t
    simp [qsol, cos_sq_add_sin_sq]
  rw [hone] at hsum
  have := tendsto_nhds_unique tendsto_const_nhds hsum
  norm_num at this

end OMA.P_mo_407148

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407148.main) := by
  intro h
  exact OMA.P_mo_407148.not_tendsto
    (h 2 (by norm_num) 1 (1 / 4) 3 (by norm_num) OMA.P_mo_407148.Mrot
      OMA.P_mo_407148.Mrot_smooth OMA.P_mo_407148.Mrot_pos OMA.P_mo_407148.qsol
      OMA.P_mo_407148.psol OMA.P_mo_407148.sol).1
