import OMAStatements.S_mo_267841

open Filter Topology OMA.S_mo_267841

namespace OMA.P267841

/-- The coefficient of `z ^ n` in the series. -/
noncomputable def cf (a b c q : ℂ) (n : ℕ) : ℂ :=
  qPoch a q n * qPoch b q n / (qPoch c q n * qPoch q q n)

lemma qPoch_succ' (x q : ℂ) (n : ℕ) : qPoch x q (n + 1) = qPoch x q n * (1 - x * q ^ n) := by
  unfold qPoch
  rw [Finset.prod_range_succ]

lemma qPoch_ne_zero' (x q : ℂ) (h : ∀ n : ℕ, x * q ^ n ≠ 1) (n : ℕ) : qPoch x q n ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact sub_ne_zero.mpr (h i).symm

lemma qq_ne_one (q : ℂ) (hq1 : ‖q‖ < 1) (n : ℕ) : q * q ^ n ≠ 1 := by
  intro h
  have h2 : ‖q * q ^ n‖ < 1 := by
    rw [← pow_succ', norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq1 (Nat.succ_ne_zero n)
  rw [h, norm_one] at h2
  exact lt_irrefl _ h2

/-- The ratio of consecutive coefficients. -/
noncomputable def rho (a b c q : ℂ) (n : ℕ) : ℂ :=
  (1 - a * q ^ n) * (1 - b * q ^ n) / ((1 - c * q ^ n) * (1 - q * q ^ n))

lemma cf_succ (a b c q : ℂ) (hq1 : ‖q‖ < 1) (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (n : ℕ) :
    cf a b c q (n + 1) = cf a b c q n * rho a b c q n := by
  have h1 := qPoch_ne_zero' c q hc n
  have h2 := qPoch_ne_zero' q q (qq_ne_one q hq1) n
  have h3 : 1 - c * q ^ n ≠ 0 := sub_ne_zero.mpr (hc n).symm
  have h4 : 1 - q * q ^ n ≠ 0 := sub_ne_zero.mpr (qq_ne_one q hq1 n).symm
  unfold cf rho
  rw [qPoch_succ', qPoch_succ', qPoch_succ', qPoch_succ']
  field_simp

lemma rho_tendsto (a b c q : ℂ) (hq1 : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => rho a b c q n) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1
  have hf : ContinuousAt
      (fun t : ℂ => (1 - a * t) * (1 - b * t) / ((1 - c * t) * (1 - q * t))) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have h := hf.tendsto.comp h0
  simpa [rho, Function.comp_def] using h

lemma summable_norm_cf (a b c q : ℂ) (hq1 : ‖q‖ < 1) (hc : ∀ n : ℕ, c * q ^ n ≠ 1)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ‖cf a b c q n‖ * r ^ n) := by
  have hT : Tendsto (fun n : ℕ => r * ‖rho a b c q n‖) atTop (𝓝 r) := by
    simpa using ((rho_tendsto a b c q hq1).norm).const_mul r
  have hev : ∀ᶠ n in atTop, r * ‖rho a b c q n‖ < (r + 1) / 2 :=
    hT.eventually (gt_mem_nhds (by linarith))
  apply summable_of_ratio_norm_eventually_le (r := (r + 1) / 2) (by linarith)
  filter_upwards [hev] with n hn
  rw [cf_succ a b c q hq1 hc n]
  have hA : 0 ≤ ‖cf a b c q n‖ * r ^ n := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hA, norm_mul, pow_succ]
  calc ‖cf a b c q n‖ * ‖rho a b c q n‖ * (r ^ n * r)
      = (‖cf a b c q n‖ * r ^ n) * (r * ‖rho a b c q n‖) := by ring
    _ ≤ (‖cf a b c q n‖ * r ^ n) * ((r + 1) / 2) := mul_le_mul_of_nonneg_left hn.le hA
    _ = (r + 1) / 2 * (‖cf a b c q n‖ * r ^ n) := by ring

lemma summable_cf (a b c q : ℂ) (hq1 : ‖q‖ < 1) (hc : ∀ n : ℕ, c * q ^ n ≠ 1)
    (z : ℂ) (hz : ‖z‖ < 1) : Summable (fun n : ℕ => cf a b c q n * z ^ n) := by
  apply Summable.of_norm_bounded (summable_norm_cf a b c q hq1 hc ‖z‖ (norm_nonneg _) hz)
  intro n
  rw [norm_mul, norm_pow]

lemma phi_eq (a b c q z : ℂ) : phi21 a b c q z = ∑' n : ℕ, cf a b c q n * z ^ n := rfl

lemma phi_analyticAt (a b c q : ℂ) (hq1 : ‖q‖ < 1) (hc : ∀ n : ℕ, c * q ^ n ≠ 1)
    (z : ℂ) (hz : ‖z‖ < 1) : AnalyticAt ℂ (fun w => phi21 a b c q w) z := by
  set r : ℝ := (‖z‖ + 1) / 2 with hrdef
  have hz0 := norm_nonneg z
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by linarith
  have hzr : ‖z‖ < r := by linarith
  have hD : DifferentiableOn ℂ (fun w => ∑' n : ℕ, cf a b c q n * w ^ n) (Metric.ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (summable_norm_cf a b c q hq1 hc r hr0 hr1)
    · intro n
      exact ((differentiable_const _).mul (differentiable_pow n)).differentiableOn
    · exact Metric.isOpen_ball
    · intro n w hw
      rw [norm_mul, norm_pow]
      have hw' : ‖w‖ ≤ r := by rw [mem_ball_zero_iff] at hw; exact hw.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' n) (norm_nonneg _)
  exact hD.analyticAt (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact hzr))

lemma func_eq (a b c q : ℂ) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hc : ∀ n : ℕ, c * q ^ n ≠ 1)
    (z : ℂ) (hz : ‖z‖ < 1) :
    (1 - z) * phi21 a b c q z =
      (1 + c / q - (a + b) * z) * phi21 a b c q (q * z)
        - (c / q - a * b * z) * phi21 a b c q (q ^ 2 * z) := by
  have hqn : ‖q‖ ≤ 1 := hq1.le
  have hqz : ‖q * z‖ < 1 := by
    rw [norm_mul]
    calc ‖q‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hqn (norm_nonneg _)
      _ < 1 := by linarith
  have hq2z : ‖q ^ 2 * z‖ < 1 := by
    rw [norm_mul, norm_pow]
    have : ‖q‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hqn
    calc ‖q‖ ^ 2 * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ < 1 := by linarith
  have h1 := (summable_cf a b c q hq1 hc z hz).hasSum
  have h2 := (summable_cf a b c q hq1 hc (q * z) hqz).hasSum
  have h3 := (summable_cf a b c q hq1 hc (q ^ 2 * z) hq2z).hasSum
  rw [← phi_eq] at h1 h2 h3
  set P0 := phi21 a b c q z
  set P1 := phi21 a b c q (q * z)
  set P2 := phi21 a b c q (q ^ 2 * z)
  let A : ℕ → ℂ := fun n => cf a b c q n * z ^ n * ((1 - q ^ n) * (1 - c / q * q ^ n))
  let B : ℕ → ℂ := fun n => cf a b c q n * z ^ (n + 1) * ((1 - a * q ^ n) * (1 - b * q ^ n))
  have hA : HasSum A (P0 - (1 + c / q) * P1 + c / q * P2) := by
    have h := (h1.sub (h2.mul_left (1 + c / q))).add (h3.mul_left (c / q))
    have e : A = fun n => cf a b c q n * z ^ n - (1 + c / q) * (cf a b c q n * (q * z) ^ n)
        + c / q * (cf a b c q n * (q ^ 2 * z) ^ n) := by
      funext n
      simp only [A]
      rw [mul_pow, mul_pow, ← pow_mul]
      ring
    rw [e]
    exact h
  have hB : HasSum B (z * (P0 - (a + b) * P1 + a * b * P2)) := by
    have h := ((h1.sub (h2.mul_left (a + b))).add (h3.mul_left (a * b))).mul_left z
    have e : B = fun n => z * (cf a b c q n * z ^ n - (a + b) * (cf a b c q n * (q * z) ^ n)
        + a * b * (cf a b c q n * (q ^ 2 * z) ^ n)) := by
      funext n
      simp only [B]
      rw [mul_pow, mul_pow, ← pow_mul]
      ring
    rw [e]
    exact h
  have hA0 : A 0 = 0 := by simp [A]
  have hAB : (fun n => A (n + 1)) = B := by
    funext n
    have h3' : 1 - c * q ^ n ≠ 0 := sub_ne_zero.mpr (hc n).symm
    have h4' : 1 - q * q ^ n ≠ 0 := sub_ne_zero.mpr (qq_ne_one q hq1 n).symm
    have e1 : c / q * q ^ (n + 1) = c * q ^ n := by
      rw [pow_succ']
      field_simp
    have e2 : rho a b c q n * ((1 - q ^ (n + 1)) * (1 - c * q ^ n))
        = (1 - a * q ^ n) * (1 - b * q ^ n) := by
      unfold rho
      rw [pow_succ', div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h3' h4')]
      ring
    simp only [A, B]
    rw [cf_succ a b c q hq1 hc n, e1]
    linear_combination (cf a b c q n * z ^ (n + 1)) * e2
  have hshift := (hasSum_nat_add_iff' 1).mpr hA
  rw [hAB] at hshift
  simp only [Finset.range_one, Finset.sum_singleton, hA0, sub_zero] at hshift
  have huniq := hshift.unique hB
  linear_combination huniq

/-- The successive continuations. -/
noncomputable def G (a b c q : ℂ) : ℕ → ℂ → ℂ
  | 0 => fun z => phi21 a b c q z
  | k + 1 => fun z =>
      ((1 + c / q - (a + b) * z) * G a b c q k (q * z)
        - (c / q - a * b * z) * G a b c q k (q ^ 2 * z)) / (1 - z)

lemma bound_q (q z : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (k : ℕ)
    (hz : ‖z‖ < ‖q‖⁻¹ ^ (k + 1)) : ‖q * z‖ < ‖q‖⁻¹ ^ k ∧ ‖q ^ 2 * z‖ < ‖q‖⁻¹ ^ k := by
  have h1 : ‖q * z‖ < ‖q‖⁻¹ ^ k := by
    rw [norm_mul]
    calc ‖q‖ * ‖z‖ < ‖q‖ * ‖q‖⁻¹ ^ (k + 1) := mul_lt_mul_of_pos_left hz hq0
      _ = ‖q‖⁻¹ ^ k := by
        rw [pow_succ]
        field_simp
  refine ⟨h1, ?_⟩
  have h2 : ‖q ^ 2 * z‖ ≤ ‖q * z‖ := by
    rw [norm_mul, norm_mul, norm_pow, pow_two, mul_assoc]
    calc ‖q‖ * (‖q‖ * ‖z‖) ≤ 1 * (‖q‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_right hq1.le (by positivity)
      _ = ‖q‖ * ‖z‖ := one_mul _
  exact lt_of_le_of_lt h2 h1

lemma G_stable (a b c q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hc : ∀ n : ℕ, c * q ^ n ≠ 1) :
    ∀ k : ℕ, ∀ z : ℂ, ‖z‖ < ‖q‖⁻¹ ^ k → G a b c q (k + 1) z = G a b c q k z := by
  intro k
  induction k with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    have hz1 : 1 - z ≠ 0 := by
      intro h
      have : z = 1 := by linear_combination -h
      rw [this, norm_one] at hz
      exact lt_irrefl _ hz
    have hq0' : q ≠ 0 := norm_pos_iff.mp hq0
    show ((1 + c / q - (a + b) * z) * phi21 a b c q (q * z)
        - (c / q - a * b * z) * phi21 a b c q (q ^ 2 * z)) / (1 - z) = phi21 a b c q z
    rw [div_eq_iff hz1, ← func_eq a b c q hq0' hq1 hc z hz]
    ring
  | succ k ih =>
    intro z hz
    obtain ⟨h1, h2⟩ := bound_q q z hq0 hq1 k hz
    show ((1 + c / q - (a + b) * z) * G a b c q (k + 1) (q * z)
        - (c / q - a * b * z) * G a b c q (k + 1) (q ^ 2 * z)) / (1 - z) =
      ((1 + c / q - (a + b) * z) * G a b c q k (q * z)
        - (c / q - a * b * z) * G a b c q k (q ^ 2 * z)) / (1 - z)
    rw [ih _ h1, ih _ h2]

lemma G_mono (a b c q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hc : ∀ n : ℕ, c * q ^ n ≠ 1)
    (k : ℕ) (z : ℂ) (hz : ‖z‖ < ‖q‖⁻¹ ^ k) :
    ∀ j : ℕ, k ≤ j → G a b c q j z = G a b c q k z := by
  have hs : 1 ≤ ‖q‖⁻¹ := ((one_lt_inv₀ hq0).mpr hq1).le
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hkj ih =>
    have hzj : ‖z‖ < ‖q‖⁻¹ ^ j := lt_of_lt_of_le hz (pow_le_pow_right₀ hs hkj)
    rw [G_stable a b c q hq0 hq1 hc j z hzj, ih]

lemma G_agree (a b c q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hc : ∀ n : ℕ, c * q ^ n ≠ 1)
    (i j : ℕ) (z : ℂ) (hi : ‖z‖ < ‖q‖⁻¹ ^ i) (hj : ‖z‖ < ‖q‖⁻¹ ^ j) :
    G a b c q i z = G a b c q j z := by
  rcases le_total i j with h | h
  · exact (G_mono a b c q hq0 hq1 hc i z hi j h).symm
  · exact G_mono a b c q hq0 hq1 hc j z hj i h

lemma G_merom (a b c q : ℂ) (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (hc : ∀ n : ℕ, c * q ^ n ≠ 1) :
    ∀ k : ℕ, ∀ z : ℂ, ‖z‖ < ‖q‖⁻¹ ^ k → MeromorphicAt (G a b c q k) z := by
  intro k
  induction k with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    exact (phi_analyticAt a b c q hq1 hc z hz).meromorphicAt
  | succ k ih =>
    intro z hz
    obtain ⟨h1, h2⟩ := bound_q q z hq0 hq1 k hz
    have m1 : MeromorphicAt (fun w => G a b c q k (q * w)) z :=
      (ih (q * z) h1).comp_analyticAt (analyticAt_const.mul analyticAt_id)
    have m2 : MeromorphicAt (fun w => G a b c q k (q ^ 2 * w)) z :=
      (ih (q ^ 2 * z) h2).comp_analyticAt (analyticAt_const.mul analyticAt_id)
    have p1 : MeromorphicAt (fun w : ℂ => 1 + c / q - (a + b) * w) z :=
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).meromorphicAt
    have p2 : MeromorphicAt (fun w : ℂ => c / q - a * b * w) z :=
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).meromorphicAt
    have p3 : MeromorphicAt (fun w : ℂ => 1 - w) z :=
      (analyticAt_const.sub analyticAt_id).meromorphicAt
    exact ((p1.mul m1).sub (p2.mul m2)).div p3

end OMA.P267841

open OMA.P267841 in
theorem OMA.solution : type_of% @OMA.S_mo_267841.main := by
  intro a b c q hq0 hq1 hc
  have hs : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hq0).mpr hq1
  have hex : ∀ z : ℂ, ∃ k : ℕ, ‖z‖ < ‖q‖⁻¹ ^ k := fun z => pow_unbounded_of_one_lt ‖z‖ hs
  let N : ℂ → ℕ := fun z => Classical.choose (hex z)
  have hN : ∀ z, ‖z‖ < ‖q‖⁻¹ ^ N z := fun z => Classical.choose_spec (hex z)
  refine ⟨fun z => G a b c q (N z) z, ?_, ?_⟩
  · intro z
    have hball : Metric.ball (0 : ℂ) (‖q‖⁻¹ ^ N z) ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact hN z)
    have hloc : (fun w => G a b c q (N w) w) =ᶠ[𝓝 z] G a b c q (N z) := by
      filter_upwards [hball] with w hw
      rw [mem_ball_zero_iff] at hw
      exact G_agree a b c q hq0 hq1 hc (N w) (N z) w (hN w) hw
    exact (G_merom a b c q hq0 hq1 hc (N z) z (hN z)).congr
      (hloc.symm.filter_mono nhdsWithin_le_nhds)
  · intro z hz
    have h0 : ‖z‖ < ‖q‖⁻¹ ^ 0 := by rw [pow_zero]; exact hz
    show G a b c q (N z) z = phi21 a b c q z
    rw [G_mono a b c q hq0 hq1 hc 0 z h0 (N z) (Nat.zero_le _)]
    rfl
