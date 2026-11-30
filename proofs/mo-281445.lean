import OMAStatements.S_mo_281445

/-!
Skolem–Noether for `M₂(ℚ)` made concrete. To a form `q` attach the traceless integer matrix
`M_q = (q₁ 2q₀; −2q₂ −q₁)`, so `M_q² = Δ(q)·1` and `M_q M_r + M_r M_q = −2Δ(q, r)·1`.
Averaging `Y ↦ ab·Y + b·M_f Y M_u + a·M_g Y M_v − M_f M_g Y M_u M_v` (with `a = Δ(f) = Δ(u)`,
`b = Δ(g) = Δ(v)`) gives integer matrices `P` with `M_f P = P M_u` and `M_g P = P M_v`.
Its trace as a linear map is `4ab ≠ 0`, so some unit matrix `Y` gives `P ≠ 0`.
Since `det(p, M_q p) = −2 q(p)`, the intertwining gives `f(P z) = det P · u(z)` and
`g(P z) = det P · v(z)`. If `det P = 0`, each column of `P` would be a common zero of `f` and `g`,
which is impossible because `4·Res(f, g) = Δ(f, g)² − Δ(f)Δ(g) = −Δ(f)Δ(g) ≠ 0`.
Scaling by `1/√|det P|` then gives `f_T = ε u`, `g_T = ε v` with `ε = sign(det P)`.
-/

namespace MO281445Pf

open OMA.S_mo_281445

/-- The traceless matrix of a form. -/
def qmat (q : BQF) : Matrix (Fin 2) (Fin 2) ℤ := !![q.c₁, 2 * q.c₀; -2 * q.c₂, -q.c₁]

/-- The averaging map producing intertwiners. -/
def avg (f g u v : BQF) (Y : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (f.disc * g.disc) • Y + g.disc • (qmat f * Y * qmat u) + f.disc • (qmat g * Y * qmat v)
    - qmat f * qmat g * Y * (qmat u * qmat v)

theorem key1 (f g u v : BQF) (Y : Matrix (Fin 2) (Fin 2) ℤ) :
    qmat f * avg f g u v Y - avg f g u v Y * qmat u =
      (f.disc - u.disc) • (g.disc • (qmat f * Y) + qmat f * qmat g * Y * qmat v)
      + (2 * jointDisc u v) • (f.disc • (qmat g * Y) - qmat f * qmat g * Y * qmat u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [avg, qmat, BQF.disc, jointDisc, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

theorem key2 (f g u v : BQF) (Y : Matrix (Fin 2) (Fin 2) ℤ) :
    qmat g * avg f g u v Y - avg f g u v Y * qmat v =
      (2 * jointDisc f g) • (qmat g * Y * qmat u * qmat v - g.disc • (Y * qmat u))
      + (g.disc - v.disc) • (f.disc • (qmat g * Y) - qmat f * qmat g * Y * qmat u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [avg, qmat, BQF.disc, jointDisc, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

theorem inter1 (f g u v : BQF) (Y : Matrix (Fin 2) (Fin 2) ℤ) (h1 : f.disc = u.disc)
    (h2 : jointDisc u v = 0) : qmat f * avg f g u v Y = avg f g u v Y * qmat u := by
  rw [← sub_eq_zero, key1, h1, h2]
  simp

theorem inter2 (f g u v : BQF) (Y : Matrix (Fin 2) (Fin 2) ℤ) (h1 : g.disc = v.disc)
    (h2 : jointDisc f g = 0) : qmat g * avg f g u v Y = avg f g u v Y * qmat v := by
  rw [← sub_eq_zero, key2, h1, h2]
  simp

theorem trace_sum (f g u v : BQF) :
    avg f g u v !![1, 0; 0, 0] 0 0 + avg f g u v !![0, 1; 0, 0] 0 1
      + avg f g u v !![0, 0; 1, 0] 1 0 + avg f g u v !![0, 0; 0, 1] 1 1
      = 4 * f.disc * g.disc - 4 * jointDisc f g * jointDisc u v := by
  simp [avg, qmat, BQF.disc, jointDisc]
  ring

theorem eval_mul (f u : BQF) (P : Matrix (Fin 2) (Fin 2) ℤ) (h : qmat f * P = P * qmat u)
    (x y : ℝ) :
    f.eval (P 0 0 * x + P 0 1 * y) (P 1 0 * x + P 1 1 * y) =
      ((P 0 0 : ℝ) * P 1 1 - P 0 1 * P 1 0) * u.eval x y := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [qmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00 h01 h10 h11
  have r00 : (f.c₁ : ℝ) * P 0 0 + 2 * f.c₀ * P 1 0 = P 0 0 * u.c₁ - 2 * P 0 1 * u.c₂ := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h00
    push_cast at this
    linear_combination this
  have r01 : (f.c₁ : ℝ) * P 0 1 + 2 * f.c₀ * P 1 1 = 2 * P 0 0 * u.c₀ - P 0 1 * u.c₁ := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h01
    push_cast at this
    linear_combination this
  have r10 : -2 * (f.c₂ : ℝ) * P 0 0 - f.c₁ * P 1 0 = P 1 0 * u.c₁ - 2 * P 1 1 * u.c₂ := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h10
    push_cast at this
    linear_combination this
  have r11 : -2 * (f.c₂ : ℝ) * P 0 1 - f.c₁ * P 1 1 = 2 * P 1 0 * u.c₀ - P 1 1 * u.c₁ := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h11
    push_cast at this
    linear_combination this
  unfold BQF.eval
  linear_combination (1 / 2 : ℝ) * (P 1 0 * x + P 1 1 * y) * x * r00
    + (1 / 2 : ℝ) * (P 1 0 * x + P 1 1 * y) * y * r01
    - (1 / 2 : ℝ) * (P 0 0 * x + P 0 1 * y) * x * r10
    - (1 / 2 : ℝ) * (P 0 0 * x + P 0 1 * y) * y * r11

theorem common_zero (f g : BQF) (hf : f.disc ≠ 0) (hg : g.disc ≠ 0) (hfg : jointDisc f g = 0)
    (x y : ℝ) (h1 : f.eval x y = 0) (h2 : g.eval x y = 0) : x = 0 ∧ y = 0 := by
  have hD : ((f.c₁ : ℝ) ^ 2 - 4 * f.c₂ * f.c₀) * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀) ≠ 0 := by
    have := mul_ne_zero hf hg
    unfold BQF.disc at this
    exact_mod_cast this
  have hj : 2 * (f.c₂ : ℝ) * g.c₀ - f.c₁ * g.c₁ + 2 * f.c₀ * g.c₂ = 0 := by
    unfold jointDisc at hfg
    exact_mod_cast hfg
  unfold BQF.eval at h1 h2
  have hx : ((f.c₁ : ℝ) ^ 2 - 4 * f.c₂ * f.c₀) * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀) * x ^ 3 = 0 := by
    linear_combination
      (-((-4 * f.c₀ * g.c₀ * g.c₂ + 4 * f.c₀ * g.c₁ ^ 2 - 4 * f.c₁ * g.c₀ * g.c₁
          + 4 * f.c₂ * g.c₀ ^ 2) * x + (4 * f.c₀ * g.c₀ * g.c₁ - 4 * f.c₁ * g.c₀ ^ 2) * y)) * h1
      + (-((4 * f.c₀ ^ 2 * g.c₂ - 4 * f.c₀ * f.c₁ * g.c₁ - 4 * f.c₀ * f.c₂ * g.c₀
          + 4 * f.c₁ ^ 2 * g.c₀) * x + (-4 * f.c₀ ^ 2 * g.c₁ + 4 * f.c₀ * f.c₁ * g.c₀) * y)) * h2
      + ((2 * (f.c₂ : ℝ) * g.c₀ - f.c₁ * g.c₁ + 2 * f.c₀ * g.c₂) * x ^ 3) * hj
  have hy : ((f.c₁ : ℝ) ^ 2 - 4 * f.c₂ * f.c₀) * (g.c₁ ^ 2 - 4 * g.c₂ * g.c₀) * y ^ 3 = 0 := by
    linear_combination
      (-((-4 * f.c₁ * g.c₂ ^ 2 + 4 * f.c₂ * g.c₁ * g.c₂) * x
          + (4 * f.c₀ * g.c₂ ^ 2 - 4 * f.c₁ * g.c₁ * g.c₂ - 4 * f.c₂ * g.c₀ * g.c₂
          + 4 * f.c₂ * g.c₁ ^ 2) * y)) * h1
      + (-((4 * f.c₁ * f.c₂ * g.c₂ - 4 * f.c₂ ^ 2 * g.c₁) * x
          + (-4 * f.c₀ * f.c₂ * g.c₂ + 4 * f.c₁ ^ 2 * g.c₂ - 4 * f.c₁ * f.c₂ * g.c₁
          + 4 * f.c₂ ^ 2 * g.c₀) * y)) * h2
      + ((2 * (f.c₂ : ℝ) * g.c₀ - f.c₁ * g.c₁ + 2 * f.c₀ * g.c₂) * y ^ 3) * hj
  constructor
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp ((mul_eq_zero.mp hx).resolve_left hD)
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp ((mul_eq_zero.mp hy).resolve_left hD)

theorem det_ne (f g u v : BQF) (hf : f.disc ≠ 0) (hg : g.disc ≠ 0) (hfg : jointDisc f g = 0)
    (P : Matrix (Fin 2) (Fin 2) ℤ) (h1 : qmat f * P = P * qmat u)
    (h2 : qmat g * P = P * qmat v) (i j : Fin 2) (hne : P i j ≠ 0) :
    P 0 0 * P 1 1 - P 0 1 * P 1 0 ≠ 0 := by
  intro hD
  have hDr : ((P 0 0 : ℝ) * P 1 1 - P 0 1 * P 1 0) = 0 := by exact_mod_cast hD
  have a1 := eval_mul f u P h1 1 0
  have a2 := eval_mul f u P h1 0 1
  have b1 := eval_mul g v P h2 1 0
  have b2 := eval_mul g v P h2 0 1
  rw [hDr, zero_mul] at a1 a2 b1 b2
  simp only [mul_one, mul_zero, add_zero, zero_add] at a1 a2 b1 b2
  obtain ⟨c1, c2⟩ := common_zero f g hf hg hfg _ _ a1 b1
  obtain ⟨c3, c4⟩ := common_zero f g hf hg hfg _ _ a2 b2
  apply hne
  fin_cases i <;> fin_cases j
  · exact_mod_cast c1
  · exact_mod_cast c3
  · exact_mod_cast c2
  · exact_mod_cast c4

theorem good (f g u v : BQF) (hf : f.disc ≠ 0) (hg : g.disc ≠ 0) (hfg : jointDisc f g = 0)
    (hfu : f.disc = u.disc) (hgv : g.disc = v.disc) (huv : jointDisc u v = 0)
    (Y : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) (hne : avg f g u v Y i j ≠ 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, qmat f * P = P * qmat u ∧ qmat g * P = P * qmat v ∧
      P 0 0 * P 1 1 - P 0 1 * P 1 0 ≠ 0 :=
  ⟨avg f g u v Y, inter1 f g u v Y hfu huv, inter2 f g u v Y hgv hfg,
    det_ne f g u v hf hg hfg _ (inter1 f g u v Y hfu huv) (inter2 f g u v Y hgv hfg) i j hne⟩

theorem exists_P (f g u v : BQF) (hf : f.disc ≠ 0) (hg : g.disc ≠ 0) (hfg : jointDisc f g = 0)
    (hfu : f.disc = u.disc) (hgv : g.disc = v.disc) (huv : jointDisc u v = 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, qmat f * P = P * qmat u ∧ qmat g * P = P * qmat v ∧
      P 0 0 * P 1 1 - P 0 1 * P 1 0 ≠ 0 := by
  by_contra hcon
  have k : ∀ (Y : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2), avg f g u v Y i j = 0 := by
    intro Y i j
    by_contra hne
    exact hcon (good f g u v hf hg hfg hfu hgv huv Y i j hne)
  have ht := trace_sum f g u v
  simp only [k] at ht
  rw [hfg] at ht
  have h4 : 4 * f.disc * g.disc = 0 := by linear_combination -ht
  exact mul_ne_zero (mul_ne_zero (by norm_num) hf) hg h4

theorem sgn (D : ℝ) (h : D ≠ 0) : D / |D| = 1 ∨ D / |D| = -1 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · right
    rw [abs_of_neg h', div_neg, div_self h]
  · left
    rw [abs_of_pos h', div_self h]

theorem subst_eq (q : BQF) (t₁ t₂ t₃ t₄ : ℤ) (x y : ℝ) (hD : (t₁ * t₄ - t₂ * t₃ : ℝ) ≠ 0) :
    q.subst t₁ t₂ t₃ t₄ x y =
      q.eval (t₁ * x + t₂ * y) (t₃ * x + t₄ * y) / |(t₁ * t₄ - t₂ * t₃ : ℝ)| := by
  unfold BQF.subst BQF.eval
  obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt |(t₁ * t₄ - t₂ * t₃ : ℝ)| := ⟨_, rfl⟩
  have hs : s ^ 2 = |(t₁ * t₄ - t₂ * t₃ : ℝ)| := by
    rw [hs_def]
    exact Real.sq_sqrt (abs_nonneg _)
  have hs0 : s ≠ 0 := by
    rw [hs_def]
    exact (Real.sqrt_pos.mpr (abs_pos.mpr hD)).ne'
  rw [← hs_def, ← hs]
  field_simp

end MO281445Pf

open MO281445Pf in
theorem OMA.solution : type_of% @OMA.S_mo_281445.main := by
  intro f g u v _ _ _ _ hf hg hfg hfu hgv huv
  obtain ⟨P, h1, h2, hD⟩ := exists_P f g u v hf hg hfg hfu hgv huv
  refine ⟨P 0 0, P 0 1, P 1 0, P 1 1, hD, ?_⟩
  have hDr : ((P 0 0 : ℝ) * P 1 1 - P 0 1 * P 1 0) ≠ 0 := by exact_mod_cast hD
  refine ⟨_, _, sgn _ hDr, sgn _ hDr, fun x y => ⟨?_, ?_⟩⟩
  · rw [subst_eq _ _ _ _ _ _ _ hDr, eval_mul f u P h1 x y]
    ring
  · rw [subst_eq _ _ _ _ _ _ _ hDr, eval_mul g v P h2 x y]
    ring
