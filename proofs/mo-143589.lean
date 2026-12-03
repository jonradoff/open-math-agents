import OMAStatements.S_mo_143589

namespace OMA.P143589

open Set Polynomial ProbabilityTheory Filter Topology OMA.S_mo_143589

noncomputable def Efun (r : ℕ) (a b p : ℝ) : ℝ :=
  (1 - p) ^ (a / p - b) * (tailPoly r a b).eval p

noncomputable def Lval (r : ℕ) (a b : ℝ) : ℝ :=
  Real.exp (-a) * (tailPoly r a b).eval 0

noncomputable def gfun (r : ℕ) (a b p : ℝ) : ℝ :=
  p ^ 2 * (tailPoly r a b).derivative.eval p / (tailPoly r a b).eval p - a * Real.log (1 - p) +
    (b * p ^ 2 - a * p) / (1 - p)

noncomputable def Npoly (r : ℕ) (a b : ℝ) : ℝ[X] :=
  ((2 * X * (tailPoly r a b).derivative + X ^ 2 * (tailPoly r a b).derivative.derivative) *
      tailPoly r a b - X ^ 2 * (tailPoly r a b).derivative ^ 2) * (1 - X) ^ 2 +
    X * (Polynomial.C (2 * b) - Polynomial.C b * X - Polynomial.C a) * (tailPoly r a b) ^ 2

/-! Polynomial facts -/

lemma Q_ge_one {r : ℕ} {a b : ℝ} (hr : 0 < r) {p : ℝ} (hp : 0 ≤ p) (hbp : b * p ≤ a) :
    1 ≤ (tailPoly r a b).eval p := by
  unfold tailPoly
  simp only [eval_finsetSum, eval_mul, eval_prod, eval_add, eval_C, eval_X]
  have hn (j : ℕ) :
      0 ≤ (1 / (j.factorial : ℝ)) *
        ∏ i ∈ Finset.range j, (a + ((i : ℝ) - b) * p) := by
    apply mul_nonneg
    · positivity
    · apply Finset.prod_nonneg
      intro i hi
      have hip : 0 ≤ (i : ℝ) * p := mul_nonneg (Nat.cast_nonneg i) hp
      nlinarith
  have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.range r) => hn j)
    (Finset.mem_range.mpr hr)
  simpa using h

lemma Q_eval_ab {r : ℕ} {a b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    (tailPoly r a b).eval (a / b) = 1 := by
  have hb0 : b ≠ 0 := hb.ne'
  unfold tailPoly
  rw [eval_finset_sum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [eval_mul, eval_prod]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Finset.prod_range_succ']
    have h1 : b * (a / b) = a := by
      rw [mul_div_assoc']
      exact mul_div_cancel_left₀ a hb0
    have hz : eval (a / b) (Polynomial.C a + Polynomial.C (((0 : ℕ) : ℝ) - b) * X) = 0 := by
      simp only [eval_add, eval_mul, eval_C, eval_X, Nat.cast_zero]
      linear_combination -h1
    rw [hz]
    ring
  · intro h
    exact absurd (Finset.mem_range.2 hr) h

lemma Q_eval_zero {r : ℕ} {a b : ℝ} :
    (tailPoly r a b).eval 0 = ∑ j ∈ Finset.range r, a ^ j / (j.factorial : ℝ) := by
  unfold tailPoly
  simp only [eval_finset_sum, eval_mul, eval_C, eval_prod, eval_add, eval_X, mul_zero, add_zero,
    Finset.prod_const, Finset.card_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Q_eval_beta {r : ℕ} {a b p : ℝ} (hp : p ≠ 0) :
    (tailPoly r a b).eval p =
      ∑ j ∈ Finset.range r, (∏ i ∈ Finset.range j, (a / p - b + i)) * p ^ j / (j.factorial : ℝ) := by
  unfold tailPoly
  simp only [eval_finset_sum, eval_mul, eval_prod, eval_C, eval_X, eval_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hprod : (∏ i ∈ Finset.range j, (a + ((i : ℝ) - b) * p)) =
      (∏ i ∈ Finset.range j, (a / p - b + i)) * p ^ j := by
    calc
      (∏ i ∈ Finset.range j, (a + ((i : ℝ) - b) * p)) =
          ∏ i ∈ Finset.range j, ((a / p - b + i) * p) := by
        apply Finset.prod_congr rfl
        intro i hi
        field_simp
        <;> ring
      _ = (∏ i ∈ Finset.range j, (a / p - b + i)) * p ^ j := by
        rw [Finset.prod_mul_distrib]
        simp
  rw [hprod]
  ring

/-! The two integrals -/

namespace CodexW39843

lemma deriv_tail (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => -Real.exp (-y) *
      ∑ j ∈ Finset.range (n + 1), y ^ j / (j.factorial : ℝ))
      (Real.exp (-x) * x ^ n / (n.factorial : ℝ)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  induction n with
  | zero =>
    convert he.neg using 1 <;> first | rfl | (ext y; simp [Finset.sum_range_succ, Pi.neg_apply]) | simp
  | succ n ih =>
    have hp : HasDerivAt (fun y : ℝ => y ^ (n + 1) / ((n + 1).factorial : ℝ))
        (((n + 1 : ℕ) : ℝ) * x ^ n / ((n + 1).factorial : ℝ)) x := by
      simpa using ((hasDerivAt_id x).pow (n + 1)).div_const
        (((n + 1).factorial : ℝ))
    have hf : (fun y : ℝ => -Real.exp (-y) *
        ∑ j ∈ Finset.range (n + 1 + 1), y ^ j / (j.factorial : ℝ)) =
        (fun y : ℝ => (-Real.exp (-y) *
          ∑ j ∈ Finset.range (n + 1), y ^ j / (j.factorial : ℝ)) -
          Real.exp (-y) * (y ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
      funext y
      rw [Finset.sum_range_succ]
      ring
    change HasDerivAt (fun y : ℝ => -Real.exp (-y) *
      ∑ j ∈ Finset.range (n + 1 + 1), y ^ j / (j.factorial : ℝ)) _ x
    rw [hf]
    convert ih.sub (he.mul hp) using 1 <;> first | (ext y; simp only [Pi.sub_apply, Pi.mul_apply]) | skip
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hs : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring

lemma zero_sum (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (0 : ℝ) ^ j / (j.factorial : ℝ)) = 1 := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih => simpa [Finset.sum_range_succ] using ih

end CodexW39843

lemma gamma_int {r : ℕ} {a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, gammaPDFReal r 1 x =
      1 - Real.exp (-a) * ∑ j ∈ Finset.range r, a ^ j / (j.factorial : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hpdf (x : ℝ) (hx : 0 ≤ x) :
      gammaPDFReal (n + 1) 1 x = Real.exp (-x) * x ^ n / (n.factorial : ℝ) := by
    simp only [gammaPDFReal, if_pos hx, Real.one_rpow, one_mul,
      Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast]
    ring
  have hc : Continuous (fun x : ℝ => Real.exp (-x) * x ^ n / (n.factorial : ℝ)) := by
    fun_prop
  calc
    (∫ x in (0 : ℝ)..a, gammaPDFReal (↑(n + 1)) 1 x) =
        ∫ x in (0 : ℝ)..a, Real.exp (-x) * x ^ n / (n.factorial : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le ha.le] at hx
      simpa only [Nat.cast_add, Nat.cast_one] using hpdf x hx.1
    _ = (-Real.exp (-a) * ∑ j ∈ Finset.range (n + 1), a ^ j / (j.factorial : ℝ)) -
        (-Real.exp (-(0 : ℝ)) * ∑ j ∈ Finset.range (n + 1), (0 : ℝ) ^ j / (j.factorial : ℝ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => CodexW39843.deriv_tail n x) (hc.intervalIntegrable 0 a)
    _ = _ := by
      rw [CodexW39843.zero_sum]
      simp only [neg_zero, Real.exp_zero, mul_one]
      ring

namespace CodexW69258

noncomputable def c (β : ℝ) (n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, (β + i)) / (n.factorial : ℝ)

noncomputable def s (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, c β j * x ^ j

lemma c_step (β : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * c β (n + 1) = (β + n) * c β n := by
  unfold c
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

lemma gamma_prod {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Real.Gamma (β + n) = Real.Gamma β * ∏ i ∈ Finset.range n, (β + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      Finset.prod_range_succ]
    ring

lemma norm_const {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    1 / beta (n + 1) β = (β + n) * c β n := by
  unfold beta c
  rw [Real.Gamma_nat_eq_factorial]
  rw [show (n : ℝ) + 1 + β = β + (n + 1 : ℕ) by push_cast; ring,
    gamma_prod hβ, Finset.prod_range_succ]
  have hg : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma deriv_sum (β : ℝ) (n : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y : ℝ => -(1 - y) ^ β * s β (n + 1) y)
      ((β + n) * c β n * x ^ n * (1 - x) ^ (β - 1)) x := by
  have hd : HasDerivAt (fun y : ℝ => (1 - y) ^ β)
      (-β * (1 - x) ^ (β - 1)) x := by
    convert! ((hasDerivAt_id x).const_sub 1).rpow_const
      (Or.inl (show 1 - x ≠ 0 by linarith)) using 1 <;> simp only [id_eq] <;> ring
  have he : (1 - x) ^ β = (1 - x) ^ (β - 1) * (1 - x) := by
    rw [← Real.rpow_add_one (by linarith : 1 - x ≠ 0)]
    congr 1
    ring
  induction n with
  | zero => convert! hd.neg using 1 <;> simp [s, c] <;> rfl
  | succ n ih =>
    have ht := (hd.mul (((hasDerivAt_id x).pow (n + 1)).const_mul (c β (n + 1))))
    have hh := ih.sub ht
    convert! hh using 1
    · funext y
      simp only [s, Finset.sum_range_succ, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
      ring
    · rw [← c_step β n, he]
      simp only [Nat.cast_succ, Nat.add_sub_cancel, pow_succ, Pi.pow_apply, id_eq]
      ring

lemma s_zero (β : ℝ) (n : ℕ) : s β (n + 1) 0 = 1 := by
  unfold s
  rw [Finset.sum_eq_single 0]
  · simp [c]
  · intro j hj hj0
    simp [zero_pow hj0]
  · simp

end CodexW69258

lemma beta_int {r : ℕ} (hr : 0 < r) {β p : ℝ} (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ x in (0 : ℝ)..p, betaPDFReal r β x =
      1 - (1 - p) ^ β *
        ∑ j ∈ Finset.range r, (∏ i ∈ Finset.range j, (β + i)) * p ^ j / (j.factorial : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hc : ContinuousOn (fun x : ℝ =>
      (β + n) * CodexW69258.c β n * x ^ n * (1 - x) ^ (β - 1)) (Icc 0 p) := by
    apply ContinuousOn.mul
    · fun_prop
    · apply ContinuousOn.rpow_const (by fun_prop)
      intro x hx
      exact Or.inl (by linarith [hx.2])
  have hi := hc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hp0.le
  have heq : (∫ x in (0 : ℝ)..p, betaPDFReal (n + 1) β x) =
      ∫ x in (0 : ℝ)..p,
        (β + n) * CodexW69258.c β n * x ^ n * (1 - x) ^ (β - 1) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hp0.le
    intro x hx
    rw [betaPDFReal, if_pos ⟨hx.1, lt_trans hx.2 hp1⟩,
      CodexW69258.norm_const hβ]
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [show (↑(n + 1) : ℝ) = (n : ℝ) + 1 by simp, heq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => CodexW69258.deriv_sum β n (by rw [uIcc_of_le hp0.le] at hx; linarith [hx.2])) hi]
  rw [CodexW69258.s_zero]
  simp only [sub_zero, Real.one_rpow, neg_mul, mul_one, sub_neg_eq_add]
  unfold CodexW69258.s CodexW69258.c
  simp_rw [div_mul_eq_mul_div]
  ring

lemma intDiff_eq {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) {p : ℝ}
    (hp : p ∈ Ioo 0 (min 1 (a / b))) :
    integralDifference r a b p = Lval r a b - Efun r a b p := by
  have hp1 : p < 1 := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hpab : p < a / b := lt_of_lt_of_le hp.2 (min_le_right _ _)
  have hβ : 0 < a / p - b := by
    have h1 : p * b < a := (lt_div_iff₀ hb).1 hpab
    have h2 : b < a / p := (lt_div_iff₀ hp.1).2 (by linarith)
    linarith
  unfold integralDifference
  rw [beta_int hr hβ hp.1 hp1, gamma_int hr ha, ← Q_eval_beta hp.1.ne', ← Q_eval_zero (b := b)]
  unfold Lval Efun
  ring

/-! The function E -/

lemma L_pos {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) : 0 < Lval r a b := by
  unfold Lval
  rw [Q_eval_zero]
  exact mul_pos (Real.exp_pos _)
    (Finset.sum_pos (fun j _ => by positivity) (Finset.nonempty_range_iff.2 hr.ne'))

lemma L_lt_one {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) : Lval r a b < 1 := by
  unfold Lval
  rw [Q_eval_zero]
  have h1 : ∑ j ∈ Finset.range (r + 1), a ^ j / (j.factorial : ℝ) ≤ Real.exp a :=
    Real.sum_le_exp_of_nonneg ha.le (r + 1)
  rw [Finset.sum_range_succ] at h1
  have h2 : 0 < a ^ r / (r.factorial : ℝ) := by positivity
  have h3 : ∑ j ∈ Finset.range r, a ^ j / (j.factorial : ℝ) < Real.exp a := by linarith
  calc Real.exp (-a) * ∑ j ∈ Finset.range r, a ^ j / (j.factorial : ℝ)
      < Real.exp (-a) * Real.exp a := mul_lt_mul_of_pos_left h3 (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

lemma E_pos {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) {p : ℝ}
    (hp : p ∈ Ioo 0 (min 1 (a / b))) : 0 < Efun r a b p := by
  have hp1 : p < 1 := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hpab : p < a / b := lt_of_lt_of_le hp.2 (min_le_right _ _)
  have h1 : p * b < a := (lt_div_iff₀ hb).1 hpab
  unfold Efun
  apply mul_pos (Real.rpow_pos_of_pos (by linarith) _)
  exact lt_of_lt_of_le one_pos (Q_ge_one hr hp.1.le (by linarith))

lemma E_hasDeriv {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) {p : ℝ}
    (hp : p ∈ Ioo 0 (min 1 (a / b))) :
    HasDerivAt (Efun r a b) (Efun r a b p * gfun r a b p / p ^ 2) p := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have hp1 : p < 1 := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hbase : 0 < 1 - p := sub_pos.mpr hp1
  have hbp : b * p ≤ a := by
    have hab : p < a / b := lt_of_lt_of_le hp.2 (min_le_right _ _)
    have h := (lt_div_iff₀ hb).mp hab
    nlinarith
  have hQ : (tailPoly r a b).eval p ≠ 0 := by
    have h := Q_ge_one hr hp.1.le hbp
    linarith
  have hdBase : HasDerivAt (fun x : ℝ => 1 - x) (-1) p :=
    (hasDerivAt_id p).const_sub 1
  have hdExp : HasDerivAt (fun x : ℝ => a / x - b) (-a / p ^ 2) p := by
    simpa using ((hasDerivAt_const p a).div (hasDerivAt_id p) hp0).sub_const b
  have hd := (hdBase.rpow hdExp hbase).mul ((tailPoly r a b).hasDerivAt p)
  apply hd.congr_deriv
  rw [Real.rpow_sub_one hbase.ne']
  unfold Efun gfun
  field_simp
  <;> ring

lemma E_tendsto_zero {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (Efun r a b) (𝓝[>] 0) (𝓝 (Lval r a b)) := by
  have _ := And.intro hr (And.intro ha hb)
  have hd : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
    have h := ((hasDerivAt_id' (x := (0 : ℝ))).const_sub 1).log (by norm_num)
    convert h using 1
    norm_num
  have hs : Tendsto (fun t : ℝ => Real.log (1 - t) / t) (𝓝[>] 0) (𝓝 (-1)) := by
    refine hd.tendsto_slope_zero_right.congr' (Eventually.of_forall fun t => ?_)
    simp [div_eq_inv_mul]
  have hl : Tendsto (fun t : ℝ => Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hexp : Tendsto (fun t : ℝ => a * (Real.log (1 - t) / t) - b * Real.log (1 - t))
      (𝓝[>] 0) (𝓝 (-a)) := by
    have h := (hs.const_mul a).sub (hl.const_mul b)
    rw [mul_neg_one, mul_zero, sub_zero] at h
    exact h
  have h1 : Tendsto (fun t : ℝ => (1 - t) ^ (a / t - b)) (𝓝[>] 0) (𝓝 (Real.exp (-a))) := by
    refine ((Real.continuous_exp.tendsto (-a)).comp hexp).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    show Real.exp (a * (Real.log (1 - t) / t) - b * Real.log (1 - t)) = (1 - t) ^ (a / t - b)
    rw [Real.rpow_def_of_pos (show (0 : ℝ) < 1 - t by linarith [ht.2])]
    congr 1
    ring
  have h2 : Tendsto (fun t => (tailPoly r a b).eval t) (𝓝[>] 0)
      (𝓝 ((tailPoly r a b).eval 0)) :=
    ((tailPoly r a b).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  exact h1.mul h2

lemma E_tendsto_one {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    Tendsto (Efun r a b) (𝓝[<] 1) (𝓝 0) := by
  have _ := And.intro hr (And.intro ha hb)
  have hc : ContinuousAt (Efun r a b) 1 := by
    show ContinuousAt (fun p : ℝ => (1 - p) ^ (a / p - b) * (tailPoly r a b).eval p) 1
    refine ContinuousAt.mul ?_ (tailPoly r a b).continuousAt
    refine ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) ?_ (Or.inr ?_)
    · exact (continuousAt_const.div continuousAt_id one_ne_zero).sub continuousAt_const
    · show (0 : ℝ) < a / 1 - b
      rw [div_one]
      linarith
  have h1 : Efun r a b 1 = 0 := by
    unfold Efun
    rw [sub_self, div_one, Real.zero_rpow (sub_ne_zero.2 hba.ne'), zero_mul]
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  rwa [h1] at h

lemma E_tendsto_ab {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    Tendsto (Efun r a b) (𝓝[<] (a / b)) (𝓝 1) := by
  have hQ := Q_eval_ab (a := a) hr hb
  rcases hab.lt_or_eq with hlt | heq
  · have hab1 : a / b < 1 := (div_lt_one hb).2 hlt
    have hab0 : 0 < a / b := div_pos ha hb
    have hc : ContinuousAt (Efun r a b) (a / b) := by
      show ContinuousAt (fun p : ℝ => (1 - p) ^ (a / p - b) * (tailPoly r a b).eval p) (a / b)
      refine ContinuousAt.mul ?_ (tailPoly r a b).continuousAt
      refine ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) ?_ (Or.inl ?_)
      · exact (continuousAt_const.div continuousAt_id hab0.ne').sub continuousAt_const
      · show (1 : ℝ) - a / b ≠ 0
        exact sub_ne_zero.2 hab1.ne'
    have hv : Efun r a b (a / b) = 1 := by
      unfold Efun
      have hb' : a / (a / b) = b := by
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ b ha.ne']
      rw [hQ, hb', sub_self, Real.rpow_zero, one_mul]
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (a / b)))
    rwa [hv] at h
  · have h1 : a / b = 1 := by rw [heq, div_self hb.ne']
    rw [h1] at hQ ⊢
    have h0 : Tendsto (fun p : ℝ => 1 - p) (𝓝 1) (𝓝 0) := by
      have h : Tendsto (fun p : ℝ => 1 - p) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rwa [sub_self] at h
    have hxl : Tendsto (fun p : ℝ => (1 - p) * Real.log (1 - p)) (𝓝[<] 1) (𝓝 0) := by
      have := (Real.continuous_mul_log.tendsto 0).comp h0
      simp only [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hap : Tendsto (fun p : ℝ => a / p) (𝓝[<] 1) (𝓝 a) := by
      have : Tendsto (fun p : ℝ => a / p) (𝓝 1) (𝓝 (a / 1)) :=
        (continuousAt_const.div continuousAt_id one_ne_zero).tendsto
      rw [div_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hexp : Tendsto (fun p : ℝ => Real.exp (a / p * ((1 - p) * Real.log (1 - p))))
        (𝓝[<] 1) (𝓝 1) := by
      have := (Real.continuous_exp.tendsto (a * 0)).comp (hap.mul hxl)
      rw [mul_zero, Real.exp_zero] at this
      exact this
    have hQt : Tendsto (fun p => (tailPoly r a b).eval p) (𝓝[<] 1) (𝓝 1) := by
      have h := ((tailPoly r a b).continuous.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      convert h using 2
      exact hQ.symm
    have hprod := hexp.mul hQt
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with p hp
    have hp0 : p ≠ 0 := hp.1.ne'
    have hpp : a / p * p = a := div_mul_cancel₀ a hp0
    show _ = (1 - p) ^ (a / p - b) * (tailPoly r a b).eval p
    rw [Real.rpow_def_of_pos (show (0 : ℝ) < 1 - p by linarith [hp.2]), ← heq]
    congr 2
    linear_combination (-Real.log (1 - p)) * hpp

lemma E_contOn {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (Efun r a b) (Ioo 0 (min 1 (a / b))) :=
  fun _ hp => (E_hasDeriv hr ha hb hp).continuousAt.continuousWithinAt

lemma crit_of_extr {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) {q : ℝ}
    (hq : q ∈ Ioo 0 (min 1 (a / b)))
    (h : IsLocalMax (Efun r a b) q ∨ IsLocalMin (Efun r a b) q) :
    q ∈ criticalPoints (tailPoly r a b) a b := by
  have hd := E_hasDeriv hr ha hb hq
  have h0 : Efun r a b q * gfun r a b q / q ^ 2 = 0 := by
    rcases h with h | h
    · exact h.hasDerivAt_eq_zero hd
    · exact h.hasDerivAt_eq_zero hd
  have hE := E_pos hr ha hb hq
  have hq0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq.1.ne'
  have hg : gfun r a b q = 0 := by
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hE.ne'
      · exact h2
    · exact absurd h1 hq0
  exact ⟨hq, hg⟩

/-! Extremum on an open interval with boundary limits -/

lemma exists_localMax_of_tendsto {f : ℝ → ℝ} {u v A B : ℝ} (huv : u < v)
    (hf : ContinuousOn f (Ioo u v)) (hu : Tendsto f (𝓝[>] u) (𝓝 A))
    (hv : Tendsto f (𝓝[<] v) (𝓝 B)) (hBA : B < A) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo u v)
    (hA : A ≤ f p₀) : ∃ q ∈ Ioo u v, IsLocalMax f q ∧ A ≤ f q := by
  have _ := huv
  by_cases hex : ∃ p₁ ∈ Ioo u v, A < f p₁
  · obtain ⟨p₁, hp₁, hAp⟩ := hex
    have h1 : ∀ᶠ x in 𝓝[>] u, f x < f p₁ ∧ x ∈ Ioo u p₁ :=
      (hu.eventually (gt_mem_nhds hAp)).and (Ioo_mem_nhdsGT hp₁.1)
    have h2 : ∀ᶠ x in 𝓝[<] v, f x < f p₁ ∧ x ∈ Ioo p₁ v :=
      (hv.eventually (gt_mem_nhds (hBA.trans hAp))).and (Ioo_mem_nhdsLT hp₁.2)
    obtain ⟨u', hu', hsu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
    obtain ⟨v', hv', hsv⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 h2
    have hu'm : f u' < f p₁ ∧ u' ∈ Ioo u p₁ := hsu ⟨hu', le_rfl⟩
    have hv'm : f v' < f p₁ ∧ v' ∈ Ioo p₁ v := hsv ⟨le_rfl, hv'⟩
    have hsub : Icc u' v' ⊆ Ioo u v := fun x hx =>
      ⟨lt_of_lt_of_le hu'm.2.1 hx.1, lt_of_le_of_lt hx.2 hv'm.2.2⟩
    have hp₁I : p₁ ∈ Icc u' v' := ⟨hu'm.2.2.le, hv'm.2.1.le⟩
    obtain ⟨q, hq, hqmax⟩ := isCompact_Icc.exists_isMaxOn ⟨p₁, hp₁I⟩ (hf.mono hsub)
    have hfq : f p₁ ≤ f q := isMaxOn_iff.1 hqmax p₁ hp₁I
    have hqu : u' < q := by
      rcases hq.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hfq
        linarith [hu'm.1]
    have hqv : q < v' := by
      rcases hq.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hfq
        linarith [hv'm.1]
    exact ⟨q, hsub hq, hqmax.isLocalMax (Icc_mem_nhds hqu hqv), by linarith⟩
  · simp only [not_exists, not_and, not_lt] at hex
    refine ⟨p₀, hp₀, ?_, hA⟩
    have hmax : IsMaxOn f (Ioo u v) p₀ := isMaxOn_iff.2 fun x hx => le_trans (hex x hx) hA
    exact hmax.isLocalMax (Ioo_mem_nhds hp₀.1 hp₀.2)

lemma exists_localMin_of_tendsto {f : ℝ → ℝ} {u v A B : ℝ} (huv : u < v)
    (hf : ContinuousOn f (Ioo u v)) (hu : Tendsto f (𝓝[>] u) (𝓝 A))
    (hv : Tendsto f (𝓝[<] v) (𝓝 B)) (hAB : A < B) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo u v)
    (hA : f p₀ ≤ A) : ∃ q ∈ Ioo u v, IsLocalMin f q ∧ f q ≤ A := by
  obtain ⟨q, hq, hmax, hle⟩ := exists_localMax_of_tendsto (f := fun x => -f x) huv hf.neg hu.neg
    hv.neg (neg_lt_neg hAB) hp₀ (neg_le_neg hA)
  refine ⟨q, hq, ?_, by linarith⟩
  simpa using hmax.neg

/-! Finiteness of the critical set -/

lemma g_hasDeriv {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) {p : ℝ}
    (hp : p ∈ Ioo 0 (min 1 (a / b))) :
    HasDerivAt (gfun r a b)
      ((Npoly r a b).eval p / ((1 - p) ^ 2 * ((tailPoly r a b).eval p) ^ 2)) p := by
  have hp1 : p < 1 := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hpab : p < a / b := lt_of_lt_of_le hp.2 (min_le_right _ _)
  have hbp : b * p ≤ a := by
    have h := (lt_div_iff₀ hb).1 hpab
    nlinarith
  have hQ : (tailPoly r a b).eval p ≠ 0 := by
    have h := Q_ge_one hr hp.1.le hbp
    linarith
  have hden : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have hid := hasDerivAt_id p
  have hpow := hid.pow 2
  have hsub := hid.const_sub 1
  have hfirst := (hpow.mul ((tailPoly r a b).derivative.hasDerivAt p)).div
    ((tailPoly r a b).hasDerivAt p) hQ
  have hlog := (hsub.log hden).const_mul a
  have hlast := ((hpow.const_mul b).sub (hid.const_mul a)).div hsub hden
  have hd := (hfirst.sub hlog).add hlast
  unfold gfun
  apply hd.congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, id_eq, Npoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  field_simp [hQ, hden]
  <;> ring

lemma finite_zeros_of_deriv {f f' : ℝ → ℝ} {u v : ℝ}
    (hd : ∀ x ∈ Ioo u v, HasDerivAt f (f' x) x)
    (hfin : {x ∈ Ioo u v | f' x = 0}.Finite) : {x ∈ Ioo u v | f x = 0}.Finite := by
  classical
  by_contra hinf
  let t := hfin.toFinset
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (t.card + 2)
  have hle : s.card ≤ t.card + 1 := by
    apply Finset.card_le_of_interleaved
    intro x hx y hy hxy _
    have hxZ := hs hx
    have hyZ := hs hy
    have hcc : Icc x y ⊆ Ioo u v := by
      intro z hz
      exact ⟨lt_of_lt_of_le hxZ.1.1 hz.1, lt_of_le_of_lt hz.2 hyZ.1.2⟩
    have hcont : ContinuousOn f (Icc x y) := by
      intro z hz
      exact (hd z (hcc hz)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hxy hcont
      (hxZ.2.trans hyZ.2.symm)
      (fun z hz => hd z (hcc ⟨hz.1.le, hz.2.le⟩))
    refine ⟨c, ?_, hc⟩
    exact hfin.mem_toFinset.mpr ⟨hcc ⟨hc.1.le, hc.2.le⟩, hc0⟩
  omega

lemma deriv_zeros_finite {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hN : Npoly r a b ≠ 0) :
    {x ∈ Ioo 0 (min 1 (a / b)) |
      (Npoly r a b).eval x / ((1 - x) ^ 2 * ((tailPoly r a b).eval x) ^ 2) = 0}.Finite := by
  apply (Npoly r a b).roots.toFinset.finite_toSet.subset
  intro x hx
  obtain ⟨hxD, hx0⟩ := hx
  have hp1 : x < 1 := lt_of_lt_of_le hxD.2 (min_le_left _ _)
  have hpab : x < a / b := lt_of_lt_of_le hxD.2 (min_le_right _ _)
  have h1 : x * b < a := (lt_div_iff₀ hb).1 hpab
  have hQ : 1 ≤ (tailPoly r a b).eval x := Q_ge_one hr hxD.1.le (by linarith)
  have hden : (1 - x) ^ 2 * ((tailPoly r a b).eval x) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (sub_pos.2 hp1).ne') (pow_ne_zero 2 (lt_of_lt_of_le one_pos hQ).ne')
  have hN0 : (Npoly r a b).eval x = 0 := by
    rcases div_eq_zero_iff.1 hx0 with h | h
    · exact h
    · exact absurd h hden
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots hN).2 hN0

lemma C_empty_of_N {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hN : Npoly r a b = 0) : criticalPoints (tailPoly r a b) a b = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  change q ∈ Ioo 0 (min 1 (a / b)) ∧ gfun r a b q = 0 at hq
  have hg : ∀ x ∈ Ioo 0 (min 1 (a / b)), HasDerivAt (gfun r a b) 0 x := by
    intro x hx
    simpa [hN] using g_hasDeriv hr ha hb hx
  have hgzero : ∀ x ∈ Ioo 0 (min 1 (a / b)), gfun r a b x = 0 := by
    intro x hx
    have heq : gfun r a b x = gfun r a b q :=
      isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) (min 1 (a / b))).isPreconnected
        (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hg y hy).deriv) hx hq.1
    exact heq.trans hq.2
  have hE : ∀ x ∈ Ioo 0 (min 1 (a / b)), HasDerivAt (Efun r a b) 0 x := by
    intro x hx
    simpa [hgzero x hx] using E_hasDeriv hr ha hb hx
  have hconst : ∀ x ∈ Ioo 0 (min 1 (a / b)), Efun r a b x = Efun r a b q := by
    intro x hx
    exact isOpen_Ioo.is_const_of_deriv_eq_zero
      (convex_Ioo (0 : ℝ) (min 1 (a / b))).isPreconnected
      (fun y hy => (hE y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hE y hy).deriv) hx hq.1
  have hm : (0 : ℝ) < min 1 (a / b) := lt_min zero_lt_one (div_pos ha hb)
  have hev0 : Efun r a b =ᶠ[𝓝[>] 0] fun _ => Efun r a b q := by
    filter_upwards [Ioo_mem_nhdsGT hm] with x hx
    exact hconst x hx
  have hlim0 : Tendsto (Efun r a b) (𝓝[>] 0) (𝓝 (Efun r a b q)) :=
    tendsto_const_nhds.congr' hev0.symm
  have hL : Efun r a b q = Lval r a b :=
    tendsto_nhds_unique hlim0 (E_tendsto_zero hr ha hb)
  by_cases hba : b < a
  · have hmin : min 1 (a / b) = 1 := min_eq_left ((one_le_div hb).2 hba.le)
    have hev1 : Efun r a b =ᶠ[𝓝[<] (1 : ℝ)] fun _ => Efun r a b q := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with x hx
      apply hconst x
      simpa [hmin] using hx
    have hlim1 : Tendsto (Efun r a b) (𝓝[<] (1 : ℝ)) (𝓝 (Efun r a b q)) :=
      tendsto_const_nhds.congr' hev1.symm
    have hc : Efun r a b q = 0 :=
      tendsto_nhds_unique hlim1 (E_tendsto_one hr ha hb hba)
    have hpos : 0 < Lval r a b := L_pos hr ha
    linarith
  · have hab : a ≤ b := le_of_not_gt hba
    have hmin : min 1 (a / b) = a / b := min_eq_right ((div_le_one hb).2 hab)
    have hev1 : Efun r a b =ᶠ[𝓝[<] (a / b)] fun _ => Efun r a b q := by
      filter_upwards [Ioo_mem_nhdsLT (div_pos ha hb)] with x hx
      apply hconst x
      simpa [hmin] using hx
    have hlim1 : Tendsto (Efun r a b) (𝓝[<] (a / b)) (𝓝 (Efun r a b q)) :=
      tendsto_const_nhds.congr' hev1.symm
    have hc : Efun r a b q = 1 :=
      tendsto_nhds_unique hlim1 (E_tendsto_ab hr ha hb hab)
    have hlt : Lval r a b < 1 := L_lt_one hr ha
    linarith

lemma C_finite {r : ℕ} {a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    (criticalPoints (tailPoly r a b) a b).Finite := by
  by_cases hN : Npoly r a b = 0
  · rw [C_empty_of_N hr ha hb hN]
    exact Set.finite_empty
  · exact finite_zeros_of_deriv (f := gfun r a b) (fun x hx => g_hasDeriv hr ha hb hx)
      (deriv_zeros_finite hr ha hb hN)

/-! Part one -/

theorem part1 (r : ℕ) (a b : ℝ) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    (criticalPoints (tailPoly r a b) a b).Finite ∧
      ((∀ p ∈ Ioo 0 (min 1 (a / b)), 0 < integralDifference r a b p) ↔
        b < a ∧ ∀ p ∈ criticalPoints (tailPoly r a b) a b, Efun r a b p < Lval r a b) ∧
      ((∀ p ∈ Ioo 0 (min 1 (a / b)), integralDifference r a b p < 0) ↔
        a ≤ b ∧ ∀ p ∈ criticalPoints (tailPoly r a b) a b, Lval r a b < Efun r a b p) := by
  have hD : ∀ p ∈ Ioo 0 (min 1 (a / b)), integralDifference r a b p = Lval r a b - Efun r a b p :=
    fun p hp => intDiff_eq hr ha hb hp
  have hL0 : 0 < Lval r a b := L_pos hr ha
  have hL1 : Lval r a b < 1 := L_lt_one hr ha
  have hE0 : Tendsto (Efun r a b) (𝓝[>] 0) (𝓝 (Lval r a b)) := E_tendsto_zero hr ha hb
  have hcont := E_contOn hr ha hb
  refine ⟨C_finite hr ha hb, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    refine ⟨?_, fun p hp => ?_⟩
    · by_contra hab
      push_neg at hab
      have hmin : min 1 (a / b) = a / b := min_eq_right ((div_le_one hb).2 hab)
      have hlim := E_tendsto_ab hr ha hb hab
      have hev : ∀ᶠ p in 𝓝[<] (a / b), Lval r a b < Efun r a b p :=
        hlim.eventually (lt_mem_nhds hL1)
      have hev2 : ∀ᶠ p in 𝓝[<] (a / b), p ∈ Ioo 0 (a / b) := Ioo_mem_nhdsLT (div_pos ha hb)
      obtain ⟨p, hp1, hp2⟩ := (hev.and hev2).exists
      have hpD : p ∈ Ioo 0 (min 1 (a / b)) := by rw [hmin]; exact hp2
      have := h p hpD
      rw [hD p hpD] at this
      linarith
    · have hpD := hp.1
      have := h p hpD
      rw [hD p hpD] at this
      linarith
  · rintro ⟨hba, hC⟩ p hp
    rw [hD p hp]
    by_contra hcon
    have hmin : min 1 (a / b) = 1 := min_eq_left ((one_le_div hb).2 hba.le)
    rw [hmin] at hp hcont
    obtain ⟨q, hq, hqmax, hLq⟩ := exists_localMax_of_tendsto zero_lt_one hcont hE0
      (E_tendsto_one hr ha hb hba) hL0 hp (by linarith)
    have hqD : q ∈ Ioo 0 (min 1 (a / b)) := by rw [hmin]; exact hq
    have := hC q (crit_of_extr hr ha hb hqD (Or.inl hqmax))
    linarith
  · intro h
    refine ⟨?_, fun p hp => ?_⟩
    · by_contra hab
      push_neg at hab
      have hmin : min 1 (a / b) = 1 := min_eq_left ((one_le_div hb).2 hab.le)
      have hlim := E_tendsto_one hr ha hb hab
      have hev : ∀ᶠ p in 𝓝[<] (1 : ℝ), Efun r a b p < Lval r a b :=
        hlim.eventually (gt_mem_nhds hL0)
      have hev2 : ∀ᶠ p in 𝓝[<] (1 : ℝ), p ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
      obtain ⟨p, hp1, hp2⟩ := (hev.and hev2).exists
      have hpD : p ∈ Ioo 0 (min 1 (a / b)) := by rw [hmin]; exact hp2
      have := h p hpD
      rw [hD p hpD] at this
      linarith
    · have hpD := hp.1
      have := h p hpD
      rw [hD p hpD] at this
      linarith
  · rintro ⟨hab, hC⟩ p hp
    rw [hD p hp]
    by_contra hcon
    have hmin : min 1 (a / b) = a / b := min_eq_right ((div_le_one hb).2 hab)
    rw [hmin] at hp hcont
    obtain ⟨q, hq, hqmin, hLq⟩ := exists_localMin_of_tendsto (div_pos ha hb) hcont hE0
      (E_tendsto_ab hr ha hb hab) hL1 hp (by linarith)
    have hqD : q ∈ Ioo 0 (min 1 (a / b)) := by rw [hmin]; exact hq
    have := hC q (crit_of_extr hr ha hb hqD (Or.inr hqmin))
    linarith

/-! Part two -/

lemma binom_self (n : ℕ) (p : ℝ) : binomialCDF n n p = 1 := by
  unfold binomialCDF
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)
      = ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by ring

lemma binom_continuous (n r : ℕ) : Continuous (binomialCDF n r) := by
  have e : binomialCDF n r = fun p : ℝ =>
      ∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := rfl
  rw [e]
  fun_prop


namespace CodexW70251

lemma cdf_deriv (n r : ℕ) (h : r < n) (p : ℝ) :
    HasDerivAt (binomialCDF n r)
      (-(n.choose r : ℝ) * (n - r : ℕ) * p ^ r * (1 - p) ^ (n - r - 1)) p := by
  induction r with
  | zero =>
    convert (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).pow n) using 1 <;> try rfl
    · ext x
      simp [binomialCDF]
    · simp <;> ring
  | succ r ih =>
    have hi := ih (by omega)
    have ht := (((hasDerivAt_id p).pow (r + 1)).const_mul
      (n.choose (r + 1) : ℝ)).mul
      (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).pow (n - (r + 1)))
    have hc : (n.choose (r + 1) : ℝ) * (r + 1 : ℕ) =
        (n.choose r : ℝ) * (n - r : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq n r
    convert hi.add ht using 1 <;> try rfl
    · ext x
      change binomialCDF n (r + 1) x = binomialCDF n r x +
        (n.choose (r + 1) : ℝ) * x ^ (r + 1) * (1 - x) ^ (n - (r + 1))
      simp only [binomialCDF, Finset.sum_range_succ]
    · dsimp
      rw [show n - r - 1 = n - (r + 1) by omega]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, one_mul, mul_one,
        sub_self, zero_sub]
      simp only [neg_mul]
      rw [← hc]
      ring

end CodexW70251

lemma binom_strictAnti {n r : ℕ} (h : r < n) : StrictAntiOn (binomialCDF n r) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) (binom_continuous n r).continuousOn
  intro p hp
  rw [interior_Icc] at hp
  rw [(CodexW70251.cdf_deriv n r h p).deriv]
  have hc : (0 : ℝ) < n.choose r := by
    exact_mod_cast Nat.choose_pos h.le
  have hn : (0 : ℝ) < (n - r : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt h
  have hpw := pow_pos hp.1 r
  have hqw := pow_pos (sub_pos.mpr hp.2) (n - r - 1)
  nlinarith [mul_pos (mul_pos hc hn) (mul_pos hpw hqw)]

lemma poisson_lt_one {a : ℝ} (ha : 0 < a) (r : ℕ) : poissonCDF a r < 1 := by
  unfold poissonCDF
  have h1 := Real.sum_le_exp_of_nonneg ha.le (r + 1 + 1)
  rw [Finset.sum_range_succ] at h1
  have h2 : 0 < a ^ (r + 1) / ((r + 1).factorial : ℝ) :=
    div_pos (pow_pos ha _) (Nat.cast_pos.2 (Nat.factorial_pos _))
  have h3 : ∑ j ∈ Finset.range (r + 1), a ^ j / (j.factorial : ℝ) < Real.exp a := by linarith
  have h4 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-a) * ∑ j ∈ Finset.range (r + 1), a ^ j / (j.factorial : ℝ)
      < Real.exp (-a) * Real.exp a := mul_lt_mul_of_pos_left h3 (Real.exp_pos _)
    _ = 1 := h4

lemma ceil_iff {a d p : ℝ} {n : ℕ} (ha : 0 < a) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ⌈a / p - d⌉ = (n : ℤ) ↔
      (a < (n : ℝ) + d ∧ a / ((n : ℝ) + d) ≤ p ∧
        p < (if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1))) := by
  obtain ⟨hp0, hp1⟩ := hp
  rw [Int.ceil_eq_iff]
  push_cast
  have e1 : (a / p - d ≤ (n : ℝ)) ↔ a ≤ ((n : ℝ) + d) * p := by
    rw [← div_le_iff₀ hp0]
    constructor <;> intro h <;> linarith
  have e2 : ((n : ℝ) - 1 < a / p - d) ↔ ((n : ℝ) + d - 1) * p < a := by
    rw [← lt_div_iff₀ hp0]
    constructor <;> intro h <;> linarith
  rw [e1, e2]
  constructor
  · rintro ⟨hA, hB⟩
    have hnd : 0 < (n : ℝ) + d := by
      by_contra hc
      replace hc := not_lt.1 hc
      nlinarith
    refine ⟨by nlinarith, (div_le_iff₀ hnd).2 (by linarith), ?_⟩
    split_ifs with hc
    · exact hp1
    · replace hc := not_le.1 hc
      have hpos' : 0 < (n : ℝ) + d - 1 := lt_trans ha hc
      exact (lt_div_iff₀ hpos').2 (by linarith)
  · rintro ⟨h, hL, hR⟩
    have hnd : 0 < (n : ℝ) + d := lt_trans ha h
    have hB : a ≤ ((n : ℝ) + d) * p := by
      have := (div_le_iff₀ hnd).1 hL
      linarith
    refine ⟨?_, hB⟩
    split_ifs at hR with hc
    · nlinarith [mul_nonneg (sub_nonneg.2 hc) hp0.le, mul_pos ha (sub_pos.2 hp1)]
    · replace hc := not_le.1 hc
      have hpos' : 0 < (n : ℝ) + d - 1 := lt_trans ha hc
      have := (lt_div_iff₀ hpos').1 hR
      linarith

lemma left_mem {a d : ℝ} {n : ℕ} (ha : 0 < a) (h : a < (n : ℝ) + d) :
    a / ((n : ℝ) + d) ∈ Ioo (0 : ℝ) 1 := by
  have hpos : 0 < (n : ℝ) + d := lt_trans ha h
  exact ⟨div_pos ha hpos, (div_lt_one hpos).2 h⟩

lemma left_lt_right {a d : ℝ} {n : ℕ} (ha : 0 < a) (h : a < (n : ℝ) + d) :
    a / ((n : ℝ) + d) < (if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)) ∧
      (if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)) ≤ 1 := by
  have hpos : 0 < (n : ℝ) + d := lt_trans ha h
  split_ifs with hc
  · exact ⟨(div_lt_one hpos).2 h, le_rfl⟩
  · replace hc := not_le.1 hc
    have hpos' : 0 < (n : ℝ) + d - 1 := lt_trans ha hc
    exact ⟨div_lt_div_of_pos_left ha hpos' (by linarith), ((div_lt_one hpos').2 hc).le⟩

lemma part2_first {r n : ℕ} {a d : ℝ} (ha : 0 < a) (hn : r ≤ n) :
    (∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → binomialCDF n r p < poissonCDF a r) ↔
      (a < (n : ℝ) + d → binomialCDF n r (a / ((n : ℝ) + d)) < poissonCDF a r) := by
  constructor
  · intro h hlt
    have hmem := left_mem (d := d) (n := n) ha hlt
    exact h _ hmem ((ceil_iff ha hmem).2 ⟨hlt, le_rfl, (left_lt_right ha hlt).1⟩)
  · intro h p hp hc
    obtain ⟨hlt, hL, hR⟩ := (ceil_iff ha hp).1 hc
    have hF := h hlt
    rcases Nat.lt_or_ge r n with hrn | hrn
    · have hmem := left_mem (d := d) (n := n) ha hlt
      have hle : binomialCDF n r p ≤ binomialCDF n r (a / ((n : ℝ) + d)) :=
        (binom_strictAnti hrn).antitoneOn ⟨hmem.1.le, hmem.2.le⟩ ⟨hp.1.le, hp.2.le⟩ hL
      linarith
    · have hrn' : r = n := le_antisymm hn hrn
      subst hrn'
      rw [binom_self] at hF ⊢
      exact hF

lemma part2_second {r n : ℕ} {a d : ℝ} (ha : 0 < a) (hn : r ≤ n) :
    (∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → poissonCDF a r < binomialCDF n r p) ↔
      (a < (n : ℝ) + d → poissonCDF a r ≤
        binomialCDF n r (if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1))) := by
  rcases Nat.lt_or_ge r n with hrn | hrn
  · constructor
    · intro h hlt
      by_contra hcon
      replace hcon := not_le.1 hcon
      obtain ⟨hLR, hR1⟩ := left_lt_right (d := d) (n := n) ha hlt
      have hmem := left_mem (d := d) (n := n) ha hlt
      have hev : ∀ᶠ p in 𝓝[<] (if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)),
          binomialCDF n r p < poissonCDF a r :=
        (((binom_continuous n r).tendsto _).mono_left nhdsWithin_le_nhds).eventually
          (gt_mem_nhds hcon)
      have hev2 : ∀ᶠ p in 𝓝[<] (if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)),
          p ∈ Ioo (a / ((n : ℝ) + d)) (if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)) :=
        Ioo_mem_nhdsLT hLR
      obtain ⟨p, hp1, hp2⟩ := (hev.and hev2).exists
      have hpmem : p ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hmem.1 hp2.1.le, lt_of_lt_of_le hp2.2 hR1⟩
      have hc : ⌈a / p - d⌉ = (n : ℤ) := (ceil_iff ha hpmem).2 ⟨hlt, hp2.1.le, hp2.2⟩
      have := h p hpmem hc
      linarith
    · intro h p hp hc
      obtain ⟨hlt, hL, hR⟩ := (ceil_iff ha hp).1 hc
      have hF := h hlt
      obtain ⟨hLR, hR1⟩ := left_lt_right (d := d) (n := n) ha hlt
      have hmem := left_mem (d := d) (n := n) ha hlt
      have hR0 : 0 ≤ (if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)) :=
        le_trans hmem.1.le hLR.le
      have := binom_strictAnti hrn ⟨hp.1.le, hp.2.le⟩ ⟨hR0, hR1⟩ hR
      linarith
  · have hP := poisson_lt_one ha r
    have hrn' : r = n := le_antisymm hn hrn
    subst hrn'
    constructor
    · intro _ _
      rw [binom_self]
      exact hP.le
    · intro _ p _ _
      rw [binom_self]
      exact hP

end OMA.P143589

theorem OMA.solution : type_of% @OMA.S_mo_143589.main := by
  refine ⟨?_, ?_⟩
  · intro r a b hr ha hb
    exact OMA.P143589.part1 r a b hr ha hb
  · intro r a d ha
    refine ⟨⟨fun h n hn => (OMA.P143589.part2_first ha hn).1 (h n hn),
      fun h n hn => (OMA.P143589.part2_first ha hn).2 (h n hn)⟩,
      ⟨fun h n hn => (OMA.P143589.part2_second ha hn).1 (h n hn),
      fun h n hn => (OMA.P143589.part2_second ha hn).2 (h n hn)⟩⟩
