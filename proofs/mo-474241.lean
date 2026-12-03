import OMAStatements.S_mo_474241

namespace OMA.P_mo_474241

open Real

/-- The Gibbs-type bound `p log (p/q) ≥ (p - c) + p log (c/q)` for `p ≥ 0` and `c, q > 0`
(with Lean's convention `0 * log _ = 0`). -/
lemma gibbs_term (p c q : ℝ) (hp : 0 ≤ p) (hc : 0 < c) (hq : 0 < q) :
    (p - c) + p * Real.log (c / q) ≤ p * Real.log (p / q) := by
  rcases hp.lt_or_eq with hp | hp
  · have h1 : Real.log (p / q) = Real.log (p / c) + Real.log (c / q) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have h2 : 1 - (p / c)⁻¹ ≤ Real.log (p / c) := Real.one_sub_inv_le_log_of_pos (by positivity)
    have h3 : p * (1 - (p / c)⁻¹) = p - c := by
      field_simp
    rw [h1, mul_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]
  · subst hp
    simp only [zero_sub, zero_mul, add_zero, zero_div, Real.log_zero, mul_zero]
    linarith

/-- With `u = s²`, `v = t²` and `K = w + 2 s t`, the point `m = s t / K` minimizes the
KL objective over `[0, 1/2]`; its value is `-log K`. -/
lemma kl_min (s t w K m : ℝ) (hs : 0 < s) (ht : 0 < t) (hw : 0 < w)
    (hK : K = w + 2 * s * t) (hm : m = s * t / K) :
    ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2),
      OMA.S_mo_474241.kl (s ^ 2) (t ^ 2) w m ≤ OMA.S_mo_474241.kl (s ^ 2) (t ^ 2) w r := by
  have hK0 : 0 < K := by rw [hK]; positivity
  have hm0 : 0 < m := by rw [hm]; positivity
  have h12m : 1 - 2 * m = w / K := by
    rw [hm]; field_simp; rw [hK]; ring
  have h12m0 : 0 < 1 - 2 * m := by rw [h12m]; positivity
  have hmu : m / s ^ 2 = t / (s * K) := by
    rw [hm]; field_simp
  have hmv : m / t ^ 2 = s / (t * K) := by
    rw [hm]; field_simp
  have hmw : (1 - 2 * m) / w = 1 / K := by
    rw [h12m]; field_simp
  have hlogsum : Real.log (m / s ^ 2) + Real.log (m / t ^ 2) = -2 * Real.log K := by
    rw [← Real.log_mul (by positivity) (by positivity), hmu, hmv]
    have e : t / (s * K) * (s / (t * K)) = (K ^ 2)⁻¹ := by field_simp
    rw [e, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hlogw : Real.log ((1 - 2 * m) / w) = -Real.log K := by
    rw [hmw, one_div, Real.log_inv]
  have hkm : OMA.S_mo_474241.kl (s ^ 2) (t ^ 2) w m = -Real.log K := by
    simp only [OMA.S_mo_474241.kl]
    have e : m * Real.log (m / s ^ 2) + m * Real.log (m / t ^ 2) =
        m * (Real.log (m / s ^ 2) + Real.log (m / t ^ 2)) := by ring
    rw [e, hlogsum, hlogw]
    ring
  intro r hr
  obtain ⟨hr0, hr1⟩ := hr
  have g1 := gibbs_term r m (s ^ 2) hr0 hm0 (by positivity)
  have g2 := gibbs_term r m (t ^ 2) hr0 hm0 (by positivity)
  have g3 := gibbs_term (1 - 2 * r) (1 - 2 * m) w (by linarith) h12m0 hw
  rw [hkm]
  simp only [OMA.S_mo_474241.kl]
  have e2 : r * Real.log (m / s ^ 2) + r * Real.log (m / t ^ 2) = r * (-2 * Real.log K) := by
    rw [← hlogsum]; ring
  rw [hlogw] at g3
  nlinarith [e2]

/-- Cauchy-Schwarz in the form needed for the Hellinger affinity. -/
lemma cs_aux (A B x z w r : ℝ) (hAw : A ^ 2 / 2 + w = 7 / 8) (hx2 : x ^ 2 = r)
    (hz2 : z ^ 2 = 1 - 2 * r) (hB2 : B ^ 2 = w) : (A * x + B * z) ^ 2 ≤ 7 / 8 := by
  have hid : (A * x + B * z) ^ 2 + (A * z - 2 * B * x) ^ 2 / 2 =
      (A ^ 2 / 2 + B ^ 2) * (2 * x ^ 2 + z ^ 2) := by ring
  have hcalc : (A ^ 2 / 2 + B ^ 2) * (2 * x ^ 2 + z ^ 2) = 7 / 8 := by
    rw [hB2, hx2, hz2, hAw]; ring
  nlinarith [sq_nonneg (A * z - 2 * B * x)]

/-- The infimum of the squared Hellinger distance over the segment is `2 - 2 √(7/8)`. -/
lemma hell_min (s t w : ℝ) (hs : 0 < s) (ht : 0 < t) (hw : 0 < w)
    (hAw : (s + t) ^ 2 / 2 + w = 7 / 8) :
    IsLeast (OMA.S_mo_474241.hell (s ^ 2) (t ^ 2) w '' Set.Icc (0 : ℝ) (1 / 2))
      (2 - 2 * Real.sqrt (7 / 8)) := by
  have hsu : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs.le
  have hsv : Real.sqrt (t ^ 2) = t := Real.sqrt_sq ht.le
  obtain ⟨A, hA⟩ : ∃ A, A = s + t := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  rw [← hA] at hAw
  constructor
  · refine ⟨2 * A ^ 2 / 7, ⟨by positivity, by nlinarith⟩, ?_⟩
    simp only [OMA.S_mo_474241.hell, hsu, hsv, ← hA]
    have hr1 : 1 - 2 * (2 * A ^ 2 / 7) = (8 / 7) * w := by linarith
    have hsq1 : Real.sqrt (2 * A ^ 2 / 7) = A * Real.sqrt (2 / 7) := by
      rw [show 2 * A ^ 2 / 7 = A ^ 2 * (2 / 7) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hA0.le]
    have hww : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw.le
    have hsq2 : Real.sqrt w * Real.sqrt (1 - 2 * (2 * A ^ 2 / 7)) =
        w * Real.sqrt (8 / 7) := by
      rw [hr1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8 / 7)]
      calc Real.sqrt w * (Real.sqrt (8 / 7) * Real.sqrt w)
          = (Real.sqrt w * Real.sqrt w) * Real.sqrt (8 / 7) := by ring
        _ = w * Real.sqrt (8 / 7) := by rw [hww]
    have hsq3 : Real.sqrt (8 / 7) = 2 * Real.sqrt (2 / 7) := by
      rw [show (8 / 7 : ℝ) = 2 ^ 2 * (2 / 7) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hsq4 : Real.sqrt (7 / 8) = 7 / 4 * Real.sqrt (2 / 7) := by
      rw [show (7 / 8 : ℝ) = (7 / 4) ^ 2 * (2 / 7) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsq1, hsq2, hsq3, hsq4]
    have h74 : A ^ 2 + 2 * w = 7 / 4 := by linarith
    linear_combination (-2 * Real.sqrt (2 / 7)) * h74
  · rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
    simp only [OMA.S_mo_474241.hell, hsu, hsv, ← hA]
    have hx2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
    have hz2 : Real.sqrt (1 - 2 * r) ^ 2 = 1 - 2 * r := Real.sq_sqrt (by linarith)
    have hB2 : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
    have hcs := cs_aux A (Real.sqrt w) (Real.sqrt r) (Real.sqrt (1 - 2 * r)) w r hAw hx2 hz2 hB2
    have hle : A * Real.sqrt r + Real.sqrt w * Real.sqrt (1 - 2 * r) ≤ Real.sqrt (7 / 8) :=
      Real.le_sqrt_of_sq_le hcs
    linarith

end OMA.P_mo_474241

theorem OMA.solution : type_of% @OMA.S_mo_474241.main := by
  intro L
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 10 ∧ t ≤ Real.exp L / 8 :=
    ⟨min (1 / 10) (Real.exp L / 8), lt_min (by norm_num) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = t + 1 / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 - s ^ 2 - t ^ 2 := ⟨_, rfl⟩
  have hw12 : 1 / 2 ≤ w := by rw [hw, hs]; nlinarith
  have hw0 : 0 < w := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = w + 2 * s * t := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = s * t / K := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hm12 : m ≤ 1 / 2 := by
    rw [hm, div_le_iff₀ hK0, hK]; nlinarith
  have hAw : (s + t) ^ 2 / 2 + w = 7 / 8 := by rw [hw, hs]; ring
  refine ⟨s ^ 2, t ^ 2, w, m, by positivity, by positivity, hw0, by rw [hw]; ring,
    ⟨hm0.le, hm12⟩, OMA.P_mo_474241.kl_min s t w K m hs0 ht0 hw0 hK hm,
    OMA.P_mo_474241.hell_min s t w hs0 ht0 hw0 hAw, ?_⟩
  have hmu : m / s ^ 2 = t / (s * K) := by
    rw [hm]; field_simp
  have hpos : 0 < m / s ^ 2 := by positivity
  rw [Real.log_lt_iff_lt_exp hpos, hmu]
  have hs12 : 1 / 2 ≤ s := by rw [hs]; linarith
  have hK12 : 1 / 2 ≤ K := by rw [hK]; nlinarith
  have hden : 1 / 4 ≤ s * K := by nlinarith
  have hbound : t / (s * K) ≤ 4 * t := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hexp : 0 < Real.exp L := Real.exp_pos L
  linarith
