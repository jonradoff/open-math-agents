import OMAStatements.S_mo_349777

open ComplexConjugate Filter

namespace OMA.P_mo_349777

/-- The kernels `exp (n (z - conj w)^2) / (n + 1)` on `ℂ^1`. -/
noncomputable def Ks (n : ℕ) (p : (Fin 1 → ℂ) × (Fin 1 → ℂ)) : ℂ :=
  Complex.exp ((n : ℂ) * (p.1 0 - conj (p.2 0)) ^ 2) / ((n : ℂ) + 1)

theorem norm_succ (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem conj_Ks (n : ℕ) (z w : Fin 1 → ℂ) :
    conj (Ks n (z, w)) = Complex.exp ((n : ℂ) * (conj (z 0) - w 0) ^ 2) / ((n : ℂ) + 1) := by
  unfold Ks
  rw [map_div₀, ← Complex.exp_conj]
  simp [map_mul, map_pow, map_sub]

theorem herm_Ks (n : ℕ) : OMA.S_mo_349777.HermitianSesqui Set.univ (Ks n) := by
  refine ⟨fun w _ => ?_, fun z _ => ?_, fun z _ w _ => ?_⟩
  · unfold Ks
    simp only
    apply Differentiable.differentiableOn
    fun_prop
  · have : (fun w => conj (Ks n (z, w))) =
        fun w => Complex.exp ((n : ℂ) * (conj (z 0) - w 0) ^ 2) / ((n : ℂ) + 1) := by
      funext w
      exact conj_Ks n z w
    rw [this]
    apply Differentiable.differentiableOn
    fun_prop
  · rw [conj_Ks]
    unfold Ks
    simp only
    rw [show (conj (z 0) - w 0) ^ 2 = (w 0 - conj (z 0)) ^ 2 by ring]

theorem herm_zero : OMA.S_mo_349777.HermitianSesqui (d := 1) Set.univ (fun _ => 0) := by
  refine ⟨fun w _ => differentiableOn_const _, fun z _ => ?_, fun z _ w _ => ?_⟩
  · simp only [map_zero]
    exact differentiableOn_const _
  · simp

theorem diag_bound (n : ℕ) (z : Fin 1 → ℂ) : ‖Ks n (z, z)‖ ≤ 1 / ((n : ℝ) + 1) := by
  unfold Ks
  rw [norm_div, norm_succ, Complex.norm_exp]
  have hc : (n : ℂ) * (z 0 - conj (z 0)) ^ 2 = ((-((n : ℝ) * (2 * (z 0).im) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.sub_conj, mul_pow, Complex.I_sq]
    push_cast
    ring
  simp only
  rw [hc, Complex.ofReal_re]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_one_iff]
  have : 0 ≤ (n : ℝ) * (2 * (z 0).im) ^ 2 := by positivity
  linarith

theorem diag_tendsto (C : Set (Fin 1 → ℂ)) :
    TendstoUniformlyOn (fun n z => Ks n (z, z)) (fun _ => 0) atTop C := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  rw [eventually_atTop]
  refine ⟨N, fun n hn z _ => ?_⟩
  rw [dist_zero_left]
  calc ‖Ks n (z, z)‖ ≤ 1 / ((n : ℝ) + 1) := diag_bound n z
    _ ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
    _ < ε := hN

theorem off_diag (n : ℕ) : 1 ≤ ‖Ks n ((fun _ => 1), 0)‖ := by
  unfold Ks
  rw [norm_div, norm_succ, Complex.norm_exp]
  simp only [Pi.zero_apply, map_zero, sub_zero, one_pow, mul_one, Complex.natCast_re]
  rw [le_div_iff₀ (by positivity), one_mul]
  have := Real.add_one_le_exp (n : ℝ)
  linarith

end OMA.P_mo_349777

open OMA.P_mo_349777 in
theorem OMA.solution : type_of% @OMA.S_mo_349777.main := by
  intro h
  have := h 1 Set.univ isOpen_univ isConnected_univ Ks (fun _ => 0) herm_Ks herm_zero
    (fun C _ _ => diag_tendsto C) {((fun _ => 1), 0)} isCompact_singleton
    (by rw [Set.univ_prod_univ]; exact Set.subset_univ _)
  rw [tendstoUniformlyOn_singleton_iff_tendsto] at this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 this 1 one_pos
  have h1 := hN N le_rfl
  rw [dist_zero_right] at h1
  linarith [off_diag N]
