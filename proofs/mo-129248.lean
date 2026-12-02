import OMAStatements.S_mo_129248

namespace OMA.Sol129248

open MeasureTheory

/-- A bump equal to one near the origin, supported in the open interval of radius one. -/
noncomputable def b1 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- A bump equal to one near three, supported in the open interval from two to four. -/
noncomputable def b2 : ContDiffBump (3 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The witness profile: the sum of the two bumps. -/
noncomputable def g : ℝ → ℝ := ⇑b1 + ⇑b2

lemma g_apply (s : ℝ) : g s = b1 s + b2 s := rfl

lemma g_nonneg (s : ℝ) : 0 ≤ g s := add_nonneg (b1.nonneg' s) (b2.nonneg' s)

lemma g_cont : Continuous g := b1.continuous.add b2.continuous

lemma g_diff : Differentiable ℝ g := by
  have h : ContDiff ℝ 1 g := b1.contDiff.add b2.contDiff
  exact h.differentiable one_ne_zero

lemma g_hasCompactSupport : HasCompactSupport g :=
  b1.hasCompactSupport.add b2.hasCompactSupport

/-- The Schwartz witness. -/
noncomputable def w : SchwartzMap ℝ ℝ :=
  g_hasCompactSupport.toSchwartzMap (b1.contDiff.add b2.contDiff)

lemma w_coe : (⇑w : ℝ → ℝ) = g := rfl

lemma b1_zero {s : ℝ} (hs : 1 ≤ |s|) : b1 s = 0 :=
  b1.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hs)

lemma b2_zero {s : ℝ} (hs : 1 ≤ |s - 3|) : b2 s = 0 :=
  b2.zero_of_le_dist (by rw [Real.dist_eq]; exact hs)

lemma b1_pos {s : ℝ} (hs : |s| < 1) : 0 < b1 s :=
  b1.pos_of_mem_ball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hs)

lemma b2_three : b2 3 = 1 :=
  b2.one_of_mem_closedBall (Metric.mem_closedBall_self b2.rIn_pos.le)

lemma not_cm : ¬ ∀ k : ℕ, ∀ s : ℝ, 0 < s → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (⇑w) s := by
  intro h
  have h1 : g (3 / 2) = 0 := by
    rw [g_apply, b1_zero (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; norm_num),
      b2_zero (by rw [abs_of_neg (by norm_num : (3 / 2 : ℝ) - 3 < 0)]; norm_num)]
    norm_num
  have h2 : g 3 = 1 := by
    rw [g_apply, b1_zero (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]; norm_num), b2_three]
    norm_num
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope g (by norm_num : (3 / 2 : ℝ) < 3)
    g_cont.continuousOn (fun x _ => (g_diff x).differentiableWithinAt)
  have := h 1 c (by linarith [hc.1])
  rw [iteratedDeriv_one, w_coe, hcd, h1, h2] at this
  norm_num at this

lemma key (n : ℕ) (t : ℝ) (ht : 0 < t) :
    |∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) * Real.cos (t * x 0)| <
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) := by
  have hg := g_cont
  have hFc : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) => (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) := by
    fun_prop
  have hFs : HasCompactSupport
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (x 0) ^ 2 * g (‖x‖ ^ 2 / 2)) := by
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 3) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have h9 : 9 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have e1 : b1 (‖x‖ ^ 2 / 2) = 0 := b1_zero (by rw [abs_of_pos (by linarith)]; linarith)
    have e2 : b2 (‖x‖ ^ 2 / 2) = 0 := b2_zero (by rw [abs_of_pos (by linarith)]; linarith)
    show (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) = 0
    rw [g_apply, e1, e2]
    ring
  have hFi := hFc.integrable_of_hasCompactSupport (μ := volume) hFs
  have hAc : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
      (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) * |Real.cos (t * x 0)| := by
    fun_prop
  have hAi : Integrable fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
      (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) * |Real.cos (t * x 0)| :=
    hAc.integrable_of_hasCompactSupport hFs.mul_right
  have hFnn : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) :=
    fun x => mul_nonneg (sq_nonneg _) (g_nonneg _)
  -- the positive gap
  set u : ℝ := 1 / (2 * (t + 1)) with hu_def
  have hu : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hu_def, div_lt_one (by positivity)]; linarith
  have htu : t * u < 1 := by rw [hu_def, mul_one_div, div_lt_one (by positivity)]; linarith
  have htu0 : 0 < t * u := mul_pos ht hu
  have hsin : 0 < Real.sin (t * u) :=
    Real.sin_pos_of_pos_of_lt_pi htu0 (by linarith [Real.pi_gt_three])
  have hcos : |Real.cos (t * u)| < 1 := by
    have := Real.sin_sq_add_cos_sq (t * u)
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
      (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) * (1 - |Real.cos (t * x 0)|) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := EuclideanSpace.single 0 u) (by fun_prop) hFs.mul_right ?_ ?_
    · intro x
      have := abs_le.mp (Real.abs_cos_le_one (t * x 0))
      exact mul_nonneg (hFnn x) (by linarith [Real.abs_cos_le_one (t * x 0)])
    · have hx0 : (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin (n + 1))) 0 = u := by
        simp
      have hxn : ‖(EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin (n + 1)))‖ = u := by
        simp [abs_of_pos hu]
      simp only [hx0, hxn]
      have hb : 0 < g (u ^ 2 / 2) := by
        rw [g_apply]
        have : 0 < b1 (u ^ 2 / 2) := b1_pos (by
          rw [abs_of_pos (by positivity)]; nlinarith)
        linarith [b2.nonneg' (u ^ 2 / 2)]
      have : 0 < u ^ 2 * g (u ^ 2 / 2) * (1 - |Real.cos (t * u)|) := by
        have h3 : 0 < 1 - |Real.cos (t * u)| := by linarith
        positivity
      exact this.ne'
  have hsplit : (∫ x : EuclideanSpace ℝ (Fin (n + 1)),
      (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) * (1 - |Real.cos (t * x 0)|)) =
      (∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * g (‖x‖ ^ 2 / 2)) -
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) * |Real.cos (t * x 0)| := by
    rw [← integral_sub hFi hAi]
    congr 1
    ext x
    ring
  have habs : |∫ x : EuclideanSpace ℝ (Fin (n + 1)),
      (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) * Real.cos (t * x 0)| ≤
      ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) * |Real.cos (t * x 0)| := by
    have h := norm_integral_le_integral_norm (μ := volume)
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (x 0) ^ 2 * g (‖x‖ ^ 2 / 2) * Real.cos (t * x 0))
    simp only [Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    ext x
    rw [abs_mul, abs_of_nonneg (hFnn x)]
  linarith

end OMA.Sol129248

open OMA.Sol129248 in
theorem OMA.solution : type_of% @OMA.S_mo_129248.main := by
  refine ⟨w, fun s => ?_, not_cm, fun n t ht => ?_⟩
  · rw [w_coe]
    exact g_nonneg s
  · rw [w_coe]
    exact key n t ht
