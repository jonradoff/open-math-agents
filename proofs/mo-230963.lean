import OMAStatements.S_mo_230963

namespace OMA.P230963

lemma hasDeriv_u (lam L α x : ℝ) :
    HasDerivAt (OMA.S_mo_230963.u lam L α)
      (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.sinh (Real.sqrt lam * (x - L / 2)) * Real.sqrt lam)) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt lam * (x - L / 2)) (Real.sqrt lam) x := by
    simpa using ((hasDerivAt_id' x).sub_const (L / 2)).const_mul (Real.sqrt lam)
  have h2 := ((Real.hasDerivAt_cosh _).comp x h1).const_mul
    (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)))
  exact h2

lemma hasDeriv_u2 (lam L α x : ℝ) :
    HasDerivAt (fun x => α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.sinh (Real.sqrt lam * (x - L / 2)) * Real.sqrt lam))
      (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.cosh (Real.sqrt lam * (x - L / 2)) * Real.sqrt lam * Real.sqrt lam)) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt lam * (x - L / 2)) (Real.sqrt lam) x := by
    simpa using ((hasDerivAt_id' x).sub_const (L / 2)).const_mul (Real.sqrt lam)
  have h2 := (((Real.hasDerivAt_sinh _).comp x h1).mul_const (Real.sqrt lam)).const_mul
    (α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)))
  exact h2

end OMA.P230963

open OMA.P230963 in
theorem OMA.solution : type_of% @OMA.S_mo_230963.main := by
  intro lam L α hlam hL hα
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hss : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  have hsh : 0 < Real.sinh (Real.sqrt lam * L / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hc : 0 < α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) := by positivity
  have hd1 : deriv (OMA.S_mo_230963.u lam L α) = fun x =>
      α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.sinh (Real.sqrt lam * (x - L / 2)) * Real.sqrt lam) := by
    funext x
    exact (hasDeriv_u lam L α x).deriv
  have hd2 : ∀ x, deriv (deriv (OMA.S_mo_230963.u lam L α)) x =
      α / (Real.sqrt lam * Real.sinh (Real.sqrt lam * L / 2)) *
        (Real.cosh (Real.sqrt lam * (x - L / 2)) * Real.sqrt lam * Real.sqrt lam) := by
    intro x
    rw [hd1]
    exact (hasDeriv_u2 lam L α x).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hd2 x]
    unfold OMA.S_mo_230963.u
    rw [mul_assoc (Real.cosh _), hss]
    ring
  · rw [hd1]
    simp only
    rw [show Real.sqrt lam * (0 - L / 2) = -(Real.sqrt lam * L / 2) by ring, Real.sinh_neg]
    field_simp
  · rw [hd1]
    simp only
    rw [show Real.sqrt lam * (L - L / 2) = Real.sqrt lam * L / 2 by ring]
    field_simp
  · intro x hx
    unfold OMA.S_mo_230963.u
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [Real.cosh_le_cosh, abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [show (0 : ℝ) - L / 2 = -(L / 2) by ring, abs_neg, abs_of_pos (show (0 : ℝ) < L / 2 by linarith), abs_le]
    constructor <;> linarith [hx.1, hx.2]
  · unfold OMA.S_mo_230963.u
    rw [show Real.sqrt lam * (0 - L / 2) = -(Real.sqrt lam * L / 2) by ring, Real.cosh_neg]
    field_simp
  · unfold OMA.S_mo_230963.u
    rw [Real.sqrt_one]
    have h0 : (0 : ℝ) < Real.sinh (1 / 2) := Real.sinh_pos_iff.mpr (by norm_num)
    have h1 : Real.sinh (1 / 2) < Real.cosh (1 / 2) := Real.sinh_lt_cosh _
    rw [show (1 : ℝ) * (0 - 1 / 2) = -(1 / 2) by ring, Real.cosh_neg,
      show (1 : ℝ) * 1 / 2 = 1 / 2 by ring, one_mul, gt_iff_lt, div_mul_eq_mul_div, one_mul,
      one_lt_div h0]
    exact h1
  · intro lam' α' hlam' hα' M
    have hs' : 0 < Real.sqrt lam' := Real.sqrt_pos.mpr hlam'
    have hK : 0 < α' / Real.sqrt lam' := div_pos hα' hs'
    have hε : 0 < α' / Real.sqrt lam' / (|M| + 1) := div_pos hK (by positivity)
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_sinh.continuousAt (x := 0)) _ hε
    refine ⟨δ / Real.sqrt lam', div_pos hδ hs', ?_⟩
    have ht : Real.sqrt lam' * (δ / Real.sqrt lam') / 2 = δ / 2 := by field_simp
    rw [ht]
    have hsp : 0 < Real.sinh (δ / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hsmall : Real.sinh (δ / 2) < α' / Real.sqrt lam' / (|M| + 1) := by
      have hd : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have := hδε hd
      rw [Real.dist_eq, Real.sinh_zero, sub_zero, abs_of_pos hsp] at this
      exact this
    have hcosh : 1 ≤ Real.cosh (δ / 2) := Real.one_le_cosh _
    have h1 : α' / Real.sqrt lam' / Real.sinh (δ / 2) ≤
        α' / Real.sqrt lam' * (Real.cosh (δ / 2) / Real.sinh (δ / 2)) := by
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hsp.le
      nlinarith
    have h2 : |M| + 1 < α' / Real.sqrt lam' / Real.sinh (δ / 2) := by
      rw [lt_div_iff₀ hsp]
      rw [lt_div_iff₀ (by positivity)] at hsmall
      linarith [mul_comm (|M| + 1) (Real.sinh (δ / 2))]
    linarith [le_abs_self M]
