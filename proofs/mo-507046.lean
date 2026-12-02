import OMAStatements.S_mo_507046

namespace Sol507046

open OMA.S_mo_507046
open scoped ContDiff

/-- Changing one coordinate changes the squared radius by the difference of squares. -/
theorem radiusSq_update {n : ℕ} (x : Point n) (i : Fin n) (y : ℝ) :
    radiusSq (Function.update x i y) = radiusSq x - x i ^ 2 + y ^ 2 := by
  unfold radiusSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k => x k ^ 2) (Finset.mem_univ i)]
  have h : ∑ k ∈ Finset.univ.erase i, Function.update x i y k ^ 2 =
      ∑ k ∈ Finset.univ.erase i, x k ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h, Function.update_self]
  ring

/-- The second derivative of a quadratic polynomial. -/
theorem iter_quad (α β γ s : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => α * t ^ 2 + β * t + γ) s = 2 * α := by
  have h1 : deriv (fun t : ℝ => α * t ^ 2 + β * t + γ) = fun t => 2 * α * t + β := by
    funext t
    have h : HasDerivAt (fun t : ℝ => α * t ^ 2 + β * t + γ) _ t :=
      (((hasDerivAt_pow 2 t).const_mul α).add ((hasDerivAt_id t).const_mul β)).add_const γ
    rw [h.deriv]
    norm_num
    ring
  have h2 : deriv (fun t : ℝ => 2 * α * t + β) = fun _ => 2 * α := by
    funext t
    have h : HasDerivAt (fun t : ℝ => 2 * α * t + β) _ t :=
      ((hasDerivAt_id t).const_mul (2 * α)).add_const β
    rw [h.deriv]
    simp
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1, h2]

theorem iter_v {n : ℕ} (c d : ℝ) (x : Point n) (i : Fin n) :
    iteratedDeriv 2 (fun t : ℝ => c * radiusSq (Function.update x i (x i + t)) + d) 0 = 2 * c := by
  have h : (fun t : ℝ => c * radiusSq (Function.update x i (x i + t)) + d) =
      fun t : ℝ => c * t ^ 2 + (2 * c * x i) * t + (c * radiusSq x + d) := by
    funext t
    rw [radiusSq_update]
    ring
  rw [h, iter_quad]

theorem iter_u {n : ℕ} (x : Point n) (i : Fin n) :
    iteratedDeriv 2 (fun t : ℝ => radiusSq (Function.update x i (x i + t))) 0 = 2 := by
  have h : (fun t : ℝ => radiusSq (Function.update x i (x i + t))) =
      fun t : ℝ => 1 * t ^ 2 + (2 * x i) * t + radiusSq x := by
    funext t
    rw [radiusSq_update]
    ring
  rw [h, iter_quad]
  ring

theorem op_u {n : ℕ} (a : ℝ) (x : Point n) : ellipticOp a radiusSq x = -a * (2 * n) := by
  have h : ∀ i, iteratedDeriv 2 (fun t : ℝ => radiusSq (Function.update x i (x i + t))) 0 = 2 :=
    iter_u x
  simp only [ellipticOp, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem op_v {n : ℕ} (b c d : ℝ) (x : Point n) :
    ellipticOp b (fun y => c * radiusSq y + d) x = -b * (2 * c * n) := by
  have h : ∀ i, iteratedDeriv 2
      (fun t : ℝ => c * radiusSq (Function.update x i (x i + t)) + d) 0 = 2 * c :=
    iter_v c d x
  simp only [ellipticOp, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem contDiff_radiusSq {n : ℕ} : ContDiff ℝ ∞ (radiusSq : Point n → ℝ) := by
  show ContDiff ℝ ∞ (fun x : Point n => ∑ i, x i ^ 2)
  exact ContDiff.sum (fun i _ => (contDiff_apply ℝ ℝ i).pow 2)

end Sol507046

open Sol507046 OMA.S_mo_507046 in
theorem OMA.solution : type_of% @OMA.S_mo_507046.main := by
  intro n hn a b ha hab
  have hb : 0 < b := ha.trans hab
  have hc0 : 0 < a / b := div_pos ha hb
  have hc1 : a / b < 1 := (div_lt_one hb).mpr hab
  have hr : ∀ x : Point n, 0 ≤ radiusSq x := fun x => Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  refine ⟨radiusSq, fun x => a / b * radiusSq x + (1 - a / b), contDiff_radiusSq,
    (contDiff_const.mul contDiff_radiusSq).add contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact ⟨hr x, add_nonneg (mul_nonneg hc0.le (hr x)) (by linarith)⟩
  · intro x hx
    show a / b * radiusSq x + (1 - a / b) ≤ radiusSq x
    rw [hx]
    linarith
  · intro x _
    rw [op_v, op_u]
    apply le_of_eq
    field_simp
  · refine ⟨0, ?_, ?_⟩
    · simp [radiusSq]
    · show radiusSq (0 : Point n) < a / b * radiusSq (0 : Point n) + (1 - a / b)
      have h0 : radiusSq (0 : Point n) = 0 := by simp [radiusSq]
      rw [h0]
      linarith
