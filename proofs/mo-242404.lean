import OMAStatements.S_mo_242404

namespace OMA.Pf242404

open OMA.S_mo_242404 (Mat Unimod measure reduced)

/-- Column Hermite normal form of a nonsingular integer 2x2 matrix: a determinant-one
change of columns brings it to lower triangular form `!![g, 0; e, f]` with `0 < g`,
`0 ≤ e < |f|` and `g * f` equal to the determinant. -/
theorem hnf_two (p q r s : ℤ) (h : p * s - q * r ≠ 0) :
    ∃ V : Matrix (Fin 2) (Fin 2) ℤ, V.det = 1 ∧ ∃ g e f : ℤ,
      !![p, q; r, s] * V = !![g, 0; e, f] ∧ 0 < g ∧ 0 ≤ e ∧ e < |f| ∧
        g * f = p * s - q * r := by
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_cases hp0 : p = 0
    · by_cases hq0 : q = 0
      · exact absurd (by rw [hp0, hq0]; ring : p * s - q * r = 0) h
      · exact Or.inr hq0
    · exact Or.inl hp0
  have hg : 0 < (Int.gcd p q : ℤ) := by exact_mod_cast Int.gcd_pos_iff.2 hpq
  obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p q
  obtain ⟨q', hq'⟩ := Int.gcd_dvd_right p q
  have hb := Int.gcd_eq_gcd_ab p q
  generalize (Int.gcd p q : ℤ) = g at hg hp' hq' hb
  generalize Int.gcdA p q = a at hb
  generalize Int.gcdB p q = b at hb
  have hbez : p' * a + q' * b = 1 := by
    have h1 : g * (p' * a + q' * b) = g * 1 := by
      linear_combination (-a) * hp' + (-b) * hq' - hb
    exact mul_left_cancel₀ hg.ne' h1
  obtain ⟨f, hfdef⟩ : ∃ f : ℤ, f = s * p' - r * q' := ⟨_, rfl⟩
  have hgf : g * f = p * s - q * r := by
    rw [hfdef, hp', hq']; ring
  have hf : f ≠ 0 := by
    intro hf0; apply h; rw [← hgf, hf0, mul_zero]
  obtain ⟨e', he'def⟩ : ∃ e' : ℤ, e' = r * a + s * b := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = e' / f := ⟨_, rfl⟩
  have hmod : e' % f = e' - f * k := by rw [hk]; exact Int.emod_def e' f
  refine ⟨!![a + k * q', -q'; b - k * p', p'], ?_, g, e' % f, f, ?_, hg,
    Int.emod_nonneg _ hf, Int.emod_lt_abs _ hf, hgf⟩
  · rw [Matrix.det_fin_two_of]; linear_combination hbez
  · rw [Matrix.mul_fin_two, hmod]
    have h00 : p * (a + k * q') + q * (b - k * p') = g := by
      linear_combination (-1 : ℤ) * hb + (k * q') * hp' - (k * p') * hq'
    have h01 : p * -q' + q * p' = 0 := by
      linear_combination (-q') * hp' + p' * hq'
    have h10 : r * (a + k * q') + s * (b - k * p') = e' - f * k := by
      linear_combination (-1 : ℤ) * he'def + k * hfdef
    have h11 : r * -q' + s * p' = f := by
      linear_combination (-1 : ℤ) * hfdef
    rw [h00, h01, h10, h11]

/-- One linear factor grows by at most `g * |f|` under the triangular matrix. -/
theorem factor_le (x y : ℂ) (g e f : ℤ) (hg : 0 < g) (he0 : 0 ≤ e) (hef : e < |f|) :
    max ‖(g : ℂ) * x + (e : ℂ) * y‖ ‖(f : ℂ) * y‖ ≤ ((g : ℝ) * |(f : ℝ)|) * max ‖x‖ ‖y‖ := by
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have heR : (0 : ℝ) ≤ e := by exact_mod_cast he0
  have hefZ : e + 1 ≤ |f| := hef
  have hefR : (e : ℝ) + 1 ≤ |(f : ℝ)| := by exact_mod_cast hefZ
  have hx : ‖x‖ ≤ max ‖x‖ ‖y‖ := le_max_left _ _
  have hy : ‖y‖ ≤ max ‖x‖ ‖y‖ := le_max_right _ _
  have hm0 : 0 ≤ max ‖x‖ ‖y‖ := le_trans (norm_nonneg _) hx
  have hf1 : (1 : ℝ) ≤ |(f : ℝ)| := by linarith
  apply max_le
  · have h3 : 0 ≤ (|(f : ℝ)| - 1 - e) * max ‖x‖ ‖y‖ := mul_nonneg (by linarith) hm0
    have h4 : 0 ≤ ((g : ℝ) - 1) * (|(f : ℝ)| - 1) * max ‖x‖ ‖y‖ :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hm0
    calc ‖(g : ℂ) * x + (e : ℂ) * y‖ ≤ ‖(g : ℂ) * x‖ + ‖(e : ℂ) * y‖ := norm_add_le _ _
      _ = (g : ℝ) * ‖x‖ + (e : ℝ) * ‖y‖ := by
          rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
            abs_of_pos (by linarith), abs_of_nonneg heR]
      _ ≤ (g : ℝ) * max ‖x‖ ‖y‖ + (e : ℝ) * max ‖x‖ ‖y‖ := by
          have := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ g)
          have := mul_le_mul_of_nonneg_left hy heR
          linarith
      _ ≤ ((g : ℝ) * |(f : ℝ)|) * max ‖x‖ ‖y‖ := by nlinarith
  · have h5 : 0 ≤ ((g : ℝ) - 1) * |(f : ℝ)| * max ‖x‖ ‖y‖ :=
      mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) hm0
    calc ‖(f : ℂ) * y‖ = |(f : ℝ)| * ‖y‖ := by rw [norm_mul, Complex.norm_intCast]
      _ ≤ |(f : ℝ)| * max ‖x‖ ‖y‖ := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
      _ ≤ ((g : ℝ) * |(f : ℝ)|) * max ‖x‖ ‖y‖ := by nlinarith

/-- The same bound, written with the entries of `U * !![g, 0; e, f]`. -/
theorem factor_mul (U : Mat) (g e f : ℤ) (w : ℂ) (hg : 0 < g) (he0 : 0 ≤ e) (hef : e < |f|) :
    max ‖(((U * !![g, 0; e, f]) 0 0 : ℤ) : ℂ) - w * (((U * !![g, 0; e, f]) 1 0 : ℤ) : ℂ)‖
        ‖(((U * !![g, 0; e, f]) 0 1 : ℤ) : ℂ) - w * (((U * !![g, 0; e, f]) 1 1 : ℤ) : ℂ)‖ ≤
      ((g : ℝ) * |(f : ℝ)|) *
        max ‖((U 0 0 : ℤ) : ℂ) - w * ((U 1 0 : ℤ) : ℂ)‖ ‖((U 0 1 : ℤ) : ℂ) - w * ((U 1 1 : ℤ) : ℂ)‖ := by
  have h00 : (U * !![g, 0; e, f]) 0 0 = U 0 0 * g + U 0 1 * e := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (U * !![g, 0; e, f]) 1 0 = U 1 0 * g + U 1 1 * e := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (U * !![g, 0; e, f]) 0 1 = U 0 1 * f := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (U * !![g, 0; e, f]) 1 1 = U 1 1 * f := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h10, h01, h11]
  have e1 : ((U 0 0 * g + U 0 1 * e : ℤ) : ℂ) - w * ((U 1 0 * g + U 1 1 * e : ℤ) : ℂ) =
      (g : ℂ) * (((U 0 0 : ℤ) : ℂ) - w * ((U 1 0 : ℤ) : ℂ)) +
        (e : ℂ) * (((U 0 1 : ℤ) : ℂ) - w * ((U 1 1 : ℤ) : ℂ)) := by
    push_cast; ring
  have e2 : ((U 0 1 * f : ℤ) : ℂ) - w * ((U 1 1 * f : ℤ) : ℂ) =
      (f : ℂ) * (((U 0 1 : ℤ) : ℂ) - w * ((U 1 1 : ℤ) : ℂ)) := by
    push_cast; ring
  rw [e1, e2]
  exact factor_le _ _ g e f hg he0 hef

theorem measure_nonneg {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (C : Mat) : 0 ≤ measure a z C := by
  unfold OMA.S_mo_242404.measure
  exact mul_nonneg (norm_nonneg a)
    (Finset.prod_nonneg fun i _ => le_max_of_le_left (norm_nonneg _))

theorem measure_le {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (U : Mat) (g e f : ℤ) (hg : 0 < g)
    (he0 : 0 ≤ e) (hef : e < |f|) :
    measure a z (U * !![g, 0; e, f]) ≤ ((g : ℝ) * |(f : ℝ)|) ^ d * measure a z U := by
  unfold OMA.S_mo_242404.measure
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.prod_le_prod
    (fun i _ => le_max_of_le_left (norm_nonneg _))
    (fun i _ => factor_mul U g e f (z i) hg he0 hef)) (le_of_eq ?_)) (norm_nonneg a)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For every unimodular `U` there is a unimodular `V` with
`measure (B * V) ≤ |det B| ^ d * measure U`. -/
theorem step {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (B : Mat) (hB : B.det ≠ 0) (U : Unimod) :
    ∃ V : Unimod, measure a z (B * (V : Mat)) ≤
      ((|B.det| : ℤ) : ℝ) ^ d * measure a z (1 * (U : Mat)) := by
  obtain ⟨M, hMdef⟩ : ∃ M : Mat, M = ((U⁻¹ : Unimod) : Mat) * B := ⟨_, rfl⟩
  have hUM : (U : Mat) * M = B := by rw [hMdef]; exact Units.mul_inv_cancel_left U B
  have hdetU : |((U⁻¹ : Unimod) : Mat).det| = 1 :=
    Int.isUnit_iff_abs_eq.1 ((Matrix.isUnit_iff_isUnit_det _).1 (U⁻¹).isUnit)
  have hdetM : |M.det| = |B.det| := by
    rw [hMdef, Matrix.det_mul, abs_mul, hdetU, one_mul]
  have hM2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]
    intro h0; apply hB; rw [← abs_eq_zero, ← hdetM, h0, abs_zero]
  obtain ⟨V, hVdet, g, e, f, hMV, hg, he0, hef, hgf⟩ :=
    hnf_two (M 0 0) (M 0 1) (M 1 0) (M 1 1) hM2
  rw [← Matrix.eta_fin_two M] at hMV
  have hVu : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).2 (by rw [hVdet]; exact isUnit_one)
  refine ⟨hVu.unit, ?_⟩
  have h1 : |B.det| = g * |f| := by
    rw [← hdetM, Matrix.det_fin_two M, ← hgf, abs_mul, abs_of_pos hg]
  have hD : ((|B.det| : ℤ) : ℝ) = (g : ℝ) * |(f : ℝ)| := by
    rw [h1]; push_cast; try ring
  rw [hD, hVu.unit_spec, one_mul, ← hUM, mul_assoc, hMV]
  exact measure_le a z U g e f hg he0 hef

end OMA.Pf242404

open OMA.S_mo_242404 (Mat Unimod measure reduced) in
theorem OMA.solution : type_of% @OMA.S_mo_242404.main := by
  intro d _ a _ z _ B hB
  have hB0 : B.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hB; exact absurd hB (by norm_num)
  have hD0 : (0 : ℝ) ≤ ((|B.det| : ℤ) : ℝ) ^ d := by positivity
  have hbdd : BddBelow (Set.range fun U : Unimod => measure a z (B * (U : Mat))) :=
    ⟨0, by rintro _ ⟨U, rfl⟩; exact OMA.Pf242404.measure_nonneg a z _⟩
  unfold OMA.S_mo_242404.reduced
  rw [Real.mul_iInf_of_nonneg hD0]
  apply le_ciInf
  intro U
  obtain ⟨V, hV⟩ := OMA.Pf242404.step a z B hB0 U
  exact le_trans (ciInf_le hbdd V) hV
