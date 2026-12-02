import OMAStatements.S_mo_134080

open OMA.S_mo_134080

namespace OMAP134080

lemma pdf_pos {b s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < pdf b s x := by
  unfold pdf; positivity

lemma pdf_le {b s : ℝ} (hs : 0 < s) (x : ℝ) :
    pdf b s x ≤ 1 / (s * Real.sqrt (2 * Real.pi)) := by
  unfold pdf
  have hd : 0 < s * Real.sqrt (2 * Real.pi) := by positivity
  gcongr
  apply Real.exp_le_one_iff.mpr
  have : 0 ≤ (x - b) ^ 2 / (2 * s ^ 2) := by positivity
  rw [neg_div]; linarith

lemma sq_mul_pdf_le {b s : ℝ} (hs : 0 < s) (x : ℝ) :
    (x - b) ^ 2 * pdf b s x ≤ 2 * s / Real.sqrt (2 * Real.pi) := by
  unfold pdf
  have hr : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have ht0 : 0 ≤ (x - b) ^ 2 / (2 * s ^ 2) := by positivity
  have hxe : -((x - b) ^ 2) / (2 * s ^ 2) = -((x - b) ^ 2 / (2 * s ^ 2)) := by rw [neg_div]
  rw [hxe]
  generalize ht : (x - b) ^ 2 / (2 * s ^ 2) = t at ht0
  have hsq : (x - b) ^ 2 = 2 * s ^ 2 * t := by rw [← ht]; field_simp
  have h1 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (-t) := Real.exp_pos _
    nlinarith
  rw [hsq, mul_div_assoc', div_le_div_iff₀ (by positivity) hr]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * s ^ 2 * Real.sqrt (2 * Real.pi))]

lemma mix_exists_pos {n : ℕ} (w μ σ : Fin n → ℝ) (hw : (∑ i, w i) = 1)
    (hσ : ∀ i, 0 < σ i) : ∃ x, 0 < mix w μ σ x := by
  have heq (b s : ℝ) (hs : 0 < s) :
      pdf b s = ProbabilityTheory.gaussianPDFReal b (Real.toNNReal (s ^ 2)) := by
    funext x
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [pdf, Real.coe_toNNReal _ (sq_nonneg s)]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
      Real.sqrt_sq_eq_abs, abs_of_pos hs]
    simp only [div_eq_mul_inv]
    ring
  have hi (i : Fin n) : MeasureTheory.Integrable (pdf (μ i) (σ i)) := by
    rw [heq (μ i) (σ i) (hσ i)]
    exact ProbabilityTheory.integrable_gaussianPDFReal _ _
  have hv (i : Fin n) : Real.toNNReal (σ i ^ 2) ≠ 0 := by
    have hp : 0 < σ i ^ 2 := sq_pos_of_pos (hσ i)
    exact ne_of_gt (Real.toNNReal_pos.mpr hp)
  have hint (i : Fin n) :
      MeasureTheory.integral MeasureTheory.volume (pdf (μ i) (σ i)) = 1 := by
    rw [heq (μ i) (σ i) (hσ i)]
    exact ProbabilityTheory.integral_gaussianPDFReal_eq_one _ (hv i)
  have hsum : MeasureTheory.integral MeasureTheory.volume (mix w μ σ) = 1 := by
    unfold mix
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (fun i _ => (hi i).const_mul (w i))]
    simp only [MeasureTheory.integral_const_mul, hint, mul_one]
    exact hw
  by_contra hn
  push Not at hn
  have hnonpos : MeasureTheory.integral MeasureTheory.volume (mix w μ σ) ≤ 0 :=
    MeasureTheory.integral_nonpos hn
  linarith

lemma mix_continuous {n : ℕ} (w μ σ : Fin n → ℝ) : Continuous (mix w μ σ) := by
  unfold mix pdf
  fun_prop

lemma mix_exists_two_pos {n : ℕ} (w μ σ : Fin n → ℝ) (hw : (∑ i, w i) = 1)
    (hσ : ∀ i, 0 < σ i) :
    ∃ x0 x1, x0 ≠ x1 ∧ 0 < mix w μ σ x0 ∧ 0 < mix w μ σ x1 := by
  obtain ⟨x0, h0⟩ := mix_exists_pos w μ σ hw hσ
  have hopen : IsOpen {x | 0 < mix w μ σ x} := isOpen_lt continuous_const (mix_continuous w μ σ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x0 h0
  refine ⟨x0, x0 + ε / 2, ?_, h0, ?_⟩
  · intro h; linarith
  · apply hball
    rw [Metric.mem_ball, Real.dist_eq, show x0 + ε / 2 - x0 = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith

namespace CodexW91694

lemma bound (b s t x : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : 2 * s ≤ t) :
    pdf b s x ≤ (t / s) * Real.exp (b ^ 2 / (2 * s ^ 2)) * pdf 0 t x := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hscale : 4 * s ^ 2 ≤ t ^ 2 := by nlinarith
  have hx : x ^ 2 / (2 * t ^ 2) ≤ x ^ 2 / (4 * s ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by nlinarith)
  have hsq : x ^ 2 ≤ 2 * (x - b) ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (x - 2 * b)]
  have hy : x ^ 2 / (4 * s ^ 2) ≤
      (x - b) ^ 2 / (2 * s ^ 2) + b ^ 2 / (2 * s ^ 2) := by
    calc
      x ^ 2 / (4 * s ^ 2) ≤ (2 * (x - b) ^ 2 + 2 * b ^ 2) / (4 * s ^ 2) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      _ = (x - b) ^ 2 / (2 * s ^ 2) + b ^ 2 / (2 * s ^ 2) := by ring
  have he : -(x - b) ^ 2 / (2 * s ^ 2) ≤
      b ^ 2 / (2 * s ^ 2) + -(x ^ 2) / (2 * t ^ 2) := by
    simp only [neg_div]
    linarith
  have hexp := Real.exp_le_exp.mpr he
  rw [Real.exp_add] at hexp
  have hc : 0 < Real.sqrt (2 * Real.pi) := by positivity
  unfold pdf
  simp only [sub_zero]
  calc
    Real.exp (-(x - b) ^ 2 / (2 * s ^ 2)) / (s * Real.sqrt (2 * Real.pi)) ≤
        (Real.exp (b ^ 2 / (2 * s ^ 2)) * Real.exp (-(x ^ 2) / (2 * t ^ 2))) /
          (s * Real.sqrt (2 * Real.pi)) :=
      div_le_div_of_nonneg_right hexp (by positivity)
    _ = _ := by field_simp

end CodexW91694

lemma first_proposal {n : ℕ} (hn : 0 < n) (w μ σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i) :
    ∃ M0 s0 : ℝ, 0 < s0 ∧ ∀ x, mix w μ σ x ≤ M0 * pdf 0 s0 x := by
  let s0 : ℝ := 2 * ∑ i, σ i
  have hsum (i : Fin n) : σ i ≤ ∑ j, σ j :=
    Finset.single_le_sum (fun j _ => le_of_lt (hσ j)) (Finset.mem_univ i)
  have hs0 : 0 < s0 := by
    have h := hsum ⟨0, hn⟩
    have hp := hσ ⟨0, hn⟩
    dsimp [s0]
    linarith
  refine ⟨∑ i, |w i| * (s0 / σ i) * Real.exp ((μ i) ^ 2 / (2 * (σ i) ^ 2)),
    s0, hs0, ?_⟩
  intro x
  unfold mix
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hbound := CodexW91694.bound (μ i) (σ i) s0 x (hσ i) hs0
    (by dsimp [s0]; linarith [hsum i])
  calc
    w i * pdf (μ i) (σ i) x ≤ |w i| * pdf (μ i) (σ i) x :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt (pdf_pos (hσ i) x))
    _ ≤ |w i| * ((s0 / σ i) * Real.exp ((μ i) ^ 2 / (2 * (σ i) ^ 2)) * pdf 0 s0 x) :=
      mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = _ := by ring

lemma mem_printed {f : ℝ → ℝ} {M0 s0 : ℝ} (hs0 : 0 < s0)
    (hf : ∀ x, f x ≤ M0 * pdf 0 s0 x) {a : ℝ} (ha : 0 < a) :
    a ∈ printedHeights f := by
  let K : ℝ := max M0 0 / (s0 * Real.sqrt (2 * Real.pi))
  let t : ℝ := K / a + 1
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have ht : 1 ≤ t := by
    have := div_nonneg hK ha.le
    dsimp [t]
    linarith
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have hat : a * t = K + a := by
    dsimp [t]
    field_simp
  have hKt : K ≤ a * t := by linarith
  have hd : 0 < 2 * s0 ^ 2 := by positivity
  refine ⟨2 * s0 * t, s0, hs0, ?_⟩
  intro x
  have hq : t ≤ ((x - 2 * s0 * t) ^ 2 + x ^ 2) / (2 * s0 ^ 2) := by
    apply le_trans ht2
    apply (le_div_iff₀ hd).2
    nlinarith [sq_nonneg (x - s0 * t)]
  have he : t ≤ Real.exp (((x - 2 * s0 * t) ^ 2 + x ^ 2) / (2 * s0 ^ 2)) := by
    have := Real.add_one_le_exp (((x - 2 * s0 * t) ^ 2 + x ^ 2) / (2 * s0 ^ 2))
    linarith
  have hKe : K ≤ a * Real.exp (((x - 2 * s0 * t) ^ 2 + x ^ 2) / (2 * s0 ^ 2)) :=
    le_trans hKt (mul_le_mul_of_nonneg_left he ha.le)
  calc
    f x ≤ M0 * pdf 0 s0 x := hf x
    _ ≤ max M0 0 * pdf 0 s0 x :=
      mul_le_mul_of_nonneg_right (le_max_left M0 0) (pdf_pos hs0 x).le
    _ = K * Real.exp (-x ^ 2 / (2 * s0 ^ 2)) := by
      dsimp [K, pdf]
      rw [sub_zero]
      ring
    _ ≤ (a * Real.exp (((x - 2 * s0 * t) ^ 2 + x ^ 2) / (2 * s0 ^ 2))) *
        Real.exp (-x ^ 2 / (2 * s0 ^ 2)) :=
      mul_le_mul_of_nonneg_right hKe (Real.exp_pos _).le
    _ = a * Real.exp ((x - 2 * s0 * t) ^ 2 / (2 * s0 ^ 2)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      ring

lemma gm_bound {b1 s1 b2 s2 : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2) :
    ∃ b3 s3 c : ℝ, 0 < s3 ∧ 0 ≤ c ∧ (1 ≤ c → b1 = b2 ∧ s1 = s2) ∧
      ∀ x, pdf b1 s1 x * pdf b2 s2 x = (c * pdf b3 s3 x) ^ 2 := by
  let D : ℝ := s1 ^ 2 + s2 ^ 2
  let V : ℝ := 2 * s1 ^ 2 * s2 ^ 2 / D
  let B : ℝ := (b1 * s2 ^ 2 + b2 * s1 ^ 2) / D
  let A : ℝ := 2 * s1 * s2 / D
  let K : ℝ := -(b1 - b2) ^ 2 / (2 * D)
  have hD : 0 < D := by dsimp [D]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : K ≤ 0 := by
    dsimp [K]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hE : Real.exp K ≤ 1 := Real.exp_le_one_iff.mpr hK
  have hEp : 0 < Real.exp K := Real.exp_pos K
  have hAle : A ≤ 1 := by
    dsimp [A]
    apply (div_le_one hD).2
    dsimp [D]
    nlinarith [sq_nonneg (s1 - s2)]
  have hcs : (Real.sqrt (A * Real.exp K)) ^ 2 = A * Real.exp K :=
    Real.sq_sqrt (by positivity)
  have hvs : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hV.le
  refine ⟨B, Real.sqrt V, Real.sqrt (A * Real.exp K),
    Real.sqrt_pos.2 hV, Real.sqrt_nonneg _, ?_, ?_⟩
  · intro hc
    have hprod : 1 ≤ A * Real.exp K := by nlinarith
    have hpA : A * Real.exp K ≤ A := by nlinarith
    have hAe : A = 1 := by linarith
    have hEe : Real.exp K = 1 := by nlinarith
    have hKe : K = 0 := Real.exp_injective (hEe.trans Real.exp_zero.symm)
    have hb : b1 = b2 := by
      have hz : -(b1 - b2) ^ 2 = 0 := (div_eq_zero_iff).mp hKe |>.resolve_right (by positivity)
      nlinarith [sq_nonneg (b1 - b2)]
    have hs : s1 = s2 := by
      have ha : 2 * s1 * s2 = D := (div_eq_one_iff_eq (ne_of_gt hD)).mp hAe
      dsimp [D] at ha
      nlinarith [sq_nonneg (s1 - s2)]
    exact ⟨hb, hs⟩
  · intro x
    have hn1 : s1 ≠ 0 := ne_of_gt hs1
    have hn2 : s2 ≠ 0 := ne_of_gt hs2
    have hnD : D ≠ 0 := ne_of_gt hD
    have hnV : V ≠ 0 := ne_of_gt hV
    have hpi : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi :=
      Real.sq_sqrt (by positivity)
    have halg :
        -((x - b1) ^ 2) / (2 * s1 ^ 2) + -((x - b2) ^ 2) / (2 * s2 ^ 2) =
        K + 2 * (-((x - B) ^ 2) / (2 * (Real.sqrt V) ^ 2)) := by
      rw [hvs]
      dsimp [K, B, V, D]
      field_simp
      <;> ring
    have hexp :
        Real.exp (-((x - b1) ^ 2) / (2 * s1 ^ 2)) *
          Real.exp (-((x - b2) ^ 2) / (2 * s2 ^ 2)) =
        Real.exp K * (Real.exp (-((x - B) ^ 2) / (2 * (Real.sqrt V) ^ 2))) ^ 2 := by
      rw [← Real.exp_add, halg, Real.exp_add]
      congr 1
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul]
    unfold pdf
    rw [mul_pow, div_pow, mul_pow, hcs, hvs, hpi, div_mul_div_comm, hexp, hvs]
    have hden : (s1 * Real.sqrt (2 * Real.pi)) * (s2 * Real.sqrt (2 * Real.pi)) =
        s1 * s2 * (2 * Real.pi) := by
      calc
        _ = s1 * s2 * (Real.sqrt (2 * Real.pi)) ^ 2 := by ring
        _ = _ := by rw [hpi]
    rw [hden]
    dsimp [A, V]
    field_simp
    <;> ring


lemma prop_M_pos {f : ℝ → ℝ} {x0 : ℝ} (h0 : 0 < f x0) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ proposals f) : 0 < p.1 := by
  obtain ⟨hs, hle⟩ := hp
  have h := hle x0
  have hpd := pdf_pos (b := p.2.1) hs x0
  by_contra hneg
  push Not at hneg
  nlinarith

lemma prop_s_le {f : ℝ → ℝ} {x0 : ℝ} (h0 : 0 < f x0) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ proposals f) : f x0 * Real.sqrt (2 * Real.pi) * p.2.2 ≤ p.1 := by
  have hM := prop_M_pos h0 hp
  obtain ⟨hs, hle⟩ := hp
  have h := hle x0
  have h2 := pdf_le (b := p.2.1) hs x0
  have hd : 0 < p.2.2 * Real.sqrt (2 * Real.pi) := by positivity
  have h3 : f x0 ≤ p.1 * (1 / (p.2.2 * Real.sqrt (2 * Real.pi))) :=
    h.trans (mul_le_mul_of_nonneg_left h2 hM.le)
  rw [mul_one_div, le_div_iff₀ hd] at h3
  have e : f x0 * Real.sqrt (2 * Real.pi) * p.2.2 = f x0 * (p.2.2 * Real.sqrt (2 * Real.pi)) := by ring
  linarith

lemma prop_b_bound {f : ℝ → ℝ} {x0 : ℝ} (h0 : 0 ≤ f x0) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ proposals f) :
    f x0 * Real.sqrt (2 * Real.pi) * (x0 - p.2.1) ^ 2 ≤ 2 * p.1 * p.2.2 := by
  obtain ⟨hs, hle⟩ := hp
  have h := hle x0
  have hpd := pdf_pos (b := p.2.1) hs x0
  have hM : 0 ≤ p.1 := by
    by_contra hneg; push Not at hneg; nlinarith
  have h2 := sq_mul_pdf_le (b := p.2.1) hs x0
  have hr : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h3 : f x0 * (x0 - p.2.1) ^ 2 ≤ p.1 * (2 * p.2.2 / Real.sqrt (2 * Real.pi)) := by
    calc f x0 * (x0 - p.2.1) ^ 2 ≤ (p.1 * pdf p.2.1 p.2.2 x0) * (x0 - p.2.1) ^ 2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = p.1 * ((x0 - p.2.1) ^ 2 * pdf p.2.1 p.2.2 x0) := by ring
      _ ≤ p.1 * (2 * p.2.2 / Real.sqrt (2 * Real.pi)) := mul_le_mul_of_nonneg_left h2 hM
  rw [← mul_div_assoc, le_div_iff₀ hr] at h3
  have e : f x0 * Real.sqrt (2 * Real.pi) * (x0 - p.2.1) ^ 2 = f x0 * (x0 - p.2.1) ^ 2 * Real.sqrt (2 * Real.pi) := by ring
  linarith

lemma prop_s_ge {f : ℝ → ℝ} {x0 x1 : ℝ} (h0 : 0 < f x0) (h1 : 0 < f x1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ proposals f) :
    min (f x0) (f x1) * Real.sqrt (2 * Real.pi) * (x0 - x1) ^ 2 ≤ 8 * p.1 * p.2.2 := by
  have hb0 := prop_b_bound h0.le hp
  have hb1 := prop_b_bound h1.le hp
  have hr : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hm0 : min (f x0) (f x1) ≤ f x0 := min_le_left _ _
  have hm1 : min (f x0) (f x1) ≤ f x1 := min_le_right _ _
  have hmpos : 0 < min (f x0) (f x1) := lt_min h0 h1
  have hmr : 0 ≤ min (f x0) (f x1) * Real.sqrt (2 * Real.pi) := by positivity
  rcases le_total ((x0 - p.2.1) ^ 2) ((x1 - p.2.1) ^ 2) with hc | hc
  · have hd : (x0 - x1) ^ 2 ≤ 4 * (x1 - p.2.1) ^ 2 := by
      nlinarith [sq_nonneg (x0 + x1 - 2 * p.2.1)]
    have k1 := mul_le_mul_of_nonneg_left hd hmr
    have k2 := mul_le_mul_of_nonneg_right hm1
      (by positivity : (0:ℝ) ≤ Real.sqrt (2 * Real.pi) * (4 * (x1 - p.2.1) ^ 2))
    nlinarith
  · have hd : (x0 - x1) ^ 2 ≤ 4 * (x0 - p.2.1) ^ 2 := by
      nlinarith [sq_nonneg (x0 + x1 - 2 * p.2.1)]
    have k1 := mul_le_mul_of_nonneg_left hd hmr
    have k2 := mul_le_mul_of_nonneg_right hm0
      (by positivity : (0:ℝ) ≤ Real.sqrt (2 * Real.pi) * (4 * (x0 - p.2.1) ^ 2))
    nlinarith

lemma uniq {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) {x0 : ℝ} (h0 : 0 < f x0)
    {p q : ℝ × ℝ × ℝ} (hp : p ∈ proposals f) (hpmin : ∀ r ∈ proposals f, p.1 ≤ r.1)
    (hq : q ∈ proposals f) (hqmin : ∀ r ∈ proposals f, q.1 ≤ r.1) : q = p := by
  have hpq : p.1 ≤ q.1 := hpmin q hq
  have hqp : q.1 ≤ p.1 := hqmin p hp
  have hMp := prop_M_pos h0 hp
  have hq1 : q.1 = p.1 := le_antisymm hqp hpq
  obtain ⟨hs1, hle1⟩ := hp
  obtain ⟨hs2, hle2⟩ := hq
  obtain ⟨b3, s3, c, hs3, hc0, hc1, hid⟩ := gm_bound (b1 := p.2.1) (b2 := q.2.1) hs1 hs2
  have hmem : (p.1 * c, b3, s3) ∈ proposals f := by
    refine ⟨hs3, fun x => ?_⟩
    have h1 := hle1 x
    have h2 := hle2 x
    have hfx := hf0 x
    rw [hq1] at h2
    have hprod : f x * f x ≤ (p.1 * c * pdf b3 s3 x) ^ 2 := by
      calc f x * f x ≤ (p.1 * pdf p.2.1 p.2.2 x) * (p.1 * pdf q.2.1 q.2.2 x) :=
            mul_le_mul h1 h2 hfx (by linarith)
        _ = p.1 ^ 2 * (pdf p.2.1 p.2.2 x * pdf q.2.1 q.2.2 x) := by ring
        _ = (p.1 * c * pdf b3 s3 x) ^ 2 := by rw [hid x]; ring
    have hnn : 0 ≤ p.1 * c * pdf b3 s3 x :=
      mul_nonneg (mul_nonneg hMp.le hc0) (pdf_pos hs3 x).le
    exact (mul_self_le_mul_self_iff hfx hnn).mpr (hprod.trans_eq (by ring))
  have hle := hpmin _ hmem
  have hc : 1 ≤ c := by
    simp only at hle
    by_contra hlt
    push Not at hlt
    nlinarith
  obtain ⟨hb, hs⟩ := hc1 hc
  exact Prod.ext hq1 (Prod.ext hb.symm hs.symm)

lemma exists_min {f : ℝ → ℝ} {x0 x1 : ℝ} (hne : x0 ≠ x1) (h0 : 0 < f x0) (h1 : 0 < f x1)
    {M0 s0 : ℝ} (hs0 : 0 < s0) (hfirst : ∀ x, f x ≤ M0 * pdf 0 s0 x) :
    ∃ p ∈ proposals f, ∀ q ∈ proposals f, p.1 ≤ q.1 := by
  have hp0 : (M0, 0, s0) ∈ proposals f := ⟨hs0, hfirst⟩
  have hM : 0 < M0 := prop_M_pos h0 hp0
  let r : ℝ := Real.sqrt (2 * Real.pi)
  have hr : 0 < r := by dsimp [r]; positivity
  let c : ℝ := f x0 * r
  have hc : 0 < c := mul_pos h0 hr
  let a : ℝ := min (f x0) (f x1) * r * (x0 - x1) ^ 2
  have ha : 0 < a := by
    dsimp [a]
    exact mul_pos (mul_pos (lt_min h0 h1) hr) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  let lo : ℝ := a / (8 * M0)
  let hi : ℝ := M0 / c
  have hlo : 0 < lo := div_pos ha (by positivity)
  have hhi : 0 < hi := div_pos hM hc
  let B : ℝ := 2 * M0 * hi / c
  let R : ℝ := Real.sqrt B
  let S : Set (ℝ × ℝ × ℝ) :=
    {p | lo ≤ p.2.2 ∧ p.1 ≤ M0 ∧ ∀ x, f x ≤ p.1 * pdf p.2.1 (max p.2.2 lo) x}
  have hin : ∀ p ∈ proposals f, p.1 ≤ M0 → p ∈ S := by
    intro p hp hpM
    have hs : 0 < p.2.2 := hp.1
    have hl : lo ≤ p.2.2 := by
      apply (div_le_iff₀ (show 0 < 8 * M0 by positivity)).2
      have hb := prop_s_ge h0 h1 hp
      change a ≤ 8 * p.1 * p.2.2 at hb
      nlinarith [mul_le_mul_of_nonneg_right hpM (le_of_lt hs)]
    refine ⟨hl, hpM, ?_⟩
    simpa only [max_eq_left hl] using hp.2
  have hout : ∀ p ∈ S, p ∈ proposals f := by
    intro p hp
    refine ⟨lt_of_lt_of_le hlo hp.1, ?_⟩
    simpa only [max_eq_left hp.1] using hp.2.2
  have hcont (x : ℝ) :
      Continuous (fun p : ℝ × ℝ × ℝ => p.1 * pdf p.2.1 (max p.2.2 lo) x) := by
    have hs : Continuous (fun p : ℝ × ℝ × ℝ => max p.2.2 lo) :=
      continuous_snd.snd.max continuous_const
    have hn (p : ℝ × ℝ × ℝ) : max p.2.2 lo ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le hlo (le_max_right _ _))
    unfold pdf
    apply continuous_fst.mul
    apply Continuous.div
    · apply Real.continuous_exp.comp
      apply Continuous.div
      · exact ((continuous_const.sub continuous_snd.fst).pow 2).neg
      · exact continuous_const.mul (hs.pow 2)
      · intro p
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hn p))
    · exact hs.mul continuous_const
    · intro p
      exact mul_ne_zero (hn p) (ne_of_gt hr)
  have hclosed : IsClosed S := by
    have hAll : IsClosed {p : ℝ × ℝ × ℝ | ∀ x, f x ≤ p.1 * pdf p.2.1 (max p.2.2 lo) x} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_le continuous_const (hcont x)
    exact (isClosed_le continuous_const continuous_snd.snd).inter
      ((isClosed_le continuous_fst continuous_const).inter hAll)
  have hsub : S ⊆ Set.Icc 0 M0 ×ˢ (Set.Icc (x0 - R) (x0 + R) ×ˢ Set.Icc lo hi) := by
    intro p hp
    have hprop := hout p hp
    have hpM := prop_M_pos h0 hprop
    have hps : 0 < p.2.2 := hprop.1
    have hscale : p.2.2 ≤ hi := by
      apply (le_div_iff₀ hc).2
      have hb := prop_s_le h0 hprop
      change c * p.2.2 ≤ p.1 at hb
      nlinarith [hp.2.1]
    have hbound : (x0 - p.2.1) ^ 2 ≤ B := by
      apply (le_div_iff₀ hc).2
      have hb := prop_b_bound (le_of_lt h0) hprop
      change c * (x0 - p.2.1) ^ 2 ≤ 2 * p.1 * p.2.2 at hb
      have ht : p.1 * p.2.2 ≤ M0 * hi :=
        mul_le_mul hp.2.1 hscale (le_of_lt hps) (le_of_lt hM)
      nlinarith
    have habs : |x0 - p.2.1| ≤ R := Real.abs_le_sqrt hbound
    rcases abs_le.mp habs with ⟨hl, hu⟩
    exact ⟨⟨le_of_lt hpM, hp.2.1⟩, ⟨by constructor <;> linarith, hp.1, hscale⟩⟩
  have hcompact : IsCompact S :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hclosed hsub
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn ⟨(M0, 0, s0), hin _ hp0 le_rfl⟩
    continuous_fst.continuousOn
  refine ⟨p, hout p hp, ?_⟩
  intro q hq
  by_cases hqM : q.1 ≤ M0
  · exact hmin (hin q hq hqM)
  · exact le_trans hp.2.1 (le_of_lt (lt_of_not_ge hqM))

end OMAP134080

open OMAP134080

theorem OMA.solution : type_of% @OMA.S_mo_134080.main := by
  intro n hn w μ σ hw hσ hnn
  obtain ⟨x0, x1, hne, h0, h1⟩ := mix_exists_two_pos w μ σ hw hσ
  obtain ⟨M0, s0, hs0, hfirst⟩ := first_proposal hn w μ σ hσ
  have hlow : ∀ a ∈ printedHeights (mix w μ σ), 0 ≤ a := by
    rintro a ⟨b, c, hc, h⟩
    have := h b
    simp at this
    linarith [hnn b]
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
      exact csInf_le ⟨0, fun a ha => hlow a ha⟩ (mem_printed hs0 hfirst hε)
    · exact le_csInf ⟨1, mem_printed hs0 hfirst one_pos⟩ hlow
  · rintro ⟨b, c, hc, h⟩
    have := h x0
    simp at this
    linarith
  · obtain ⟨p, hp, hpmin⟩ := exists_min hne h0 h1 hs0 hfirst
    exact ⟨p, ⟨hp, hpmin⟩, fun q hq => uniq hnn h0 hp hpmin hq.1 hq.2⟩
