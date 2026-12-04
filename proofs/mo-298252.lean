import OMAStatements.S_mo_298252

/-!
Time regularity of the Poissonized random-walk mean.
1. By induction on k, |walk f k x| ≤ walk |f| k x (an average of four values is bounded by the
   average of their absolute values).
2. Hence the coefficients c_k = walk f k x / k! of the power series in mean f x satisfy
   |c_k| R^k ≤ walk |f| k x / k! * R^k, which is summable by hypothesis, so the radius of
   convergence is at least R and the sum is analytic on the open disc of radius R; multiplying by
   the entire function exp(-z) keeps analyticity.
3. For |f| ≤ C, walk |f| k x ≤ C for all k, so the hypothesis of 2 holds for every R
   (domination by C R^k / k!), and mean f x is entire.
-/

open OMA.S_mo_298252

namespace OMA.S_mo_298252.Pf

theorem walk_abs_le (f : Site → ℝ) (k : ℕ) (x : Site) :
    |walk f k x| ≤ walk (fun y => |f y|) k x := by
  induction k generalizing x with
  | zero => simp [walk]
  | succ k ih =>
    obtain ⟨a, b⟩ := x
    simp only [walk]
    obtain ⟨l1, u1⟩ := abs_le.mp (ih (a + 1, b))
    obtain ⟨l2, u2⟩ := abs_le.mp (ih (a - 1, b))
    obtain ⟨l3, u3⟩ := abs_le.mp (ih (a, b + 1))
    obtain ⟨l4, u4⟩ := abs_le.mp (ih (a, b - 1))
    rw [abs_le]
    constructor <;> linarith

theorem walk_le_const (g : Site → ℝ) (C : ℝ) (hg : ∀ y, g y ≤ C) (k : ℕ) (x : Site) :
    walk g k x ≤ C := by
  induction k generalizing x with
  | zero => simpa [walk] using hg x
  | succ k ih =>
    obtain ⟨a, b⟩ := x
    simp only [walk]
    have h1 := ih (a + 1, b)
    have h2 := ih (a - 1, b)
    have h3 := ih (a, b + 1)
    have h4 := ih (a, b - 1)
    linarith

theorem part1 (f : Site → ℝ) (x : Site) (R : NNReal) (z : ℂ) (hz : ‖z‖ < (R : ℝ))
    (hs : Summable (fun k : ℕ => walk (fun y => |f y|) k x / k.factorial * (R : ℝ) ^ k)) :
    AnalyticAt ℂ (mean f x) z := by
  let c : ℕ → ℂ := fun k => ((walk f k x / k.factorial : ℝ) : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (R : ENNReal) ≤ p.radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
    rw [FormalMultilinearSeries.ofScalars_norm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [c, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (walk_abs_le f k x) (by positivity)
  have hzR : (‖z‖₊ : ENNReal) < (R : ENNReal) := by
    have : ‖z‖₊ < R := by
      rw [← NNReal.coe_lt_coe, coe_nnnorm]
      exact hz
    exact_mod_cast this
  have hpos : 0 < p.radius := lt_of_le_of_lt zero_le (lt_of_lt_of_le hzR hrad)
  have hps := p.hasFPowerSeriesOnBall hpos
  have hmem : z ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le hzR hrad
  have han : AnalyticAt ℂ p.sum z := hps.analyticAt_of_mem hmem
  have hsum : ∀ w, p.sum w = ∑' k : ℕ, c k * w ^ k := by
    intro w
    show FormalMultilinearSeries.ofScalarsSum c w = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [smul_eq_mul]
  have hmean : mean f x = fun w => Complex.exp (-w) * p.sum w := by
    funext w
    rw [hsum w]
    rfl
  rw [hmean]
  have he : AnalyticAt ℂ (fun w : ℂ => Complex.exp (-w)) z :=
    (analyticAt_cexp).comp (analyticAt_id.neg)
  exact he.mul han

theorem part2 (f : Site → ℝ) (hb : ∃ C : ℝ, ∀ y, |f y| ≤ C) (x : Site) (z : ℂ) :
    AnalyticAt ℂ (mean f x) z := by
  obtain ⟨C, hC⟩ := hb
  let R : NNReal := ⟨‖z‖ + 1, by positivity⟩
  have hnn : ∀ k, 0 ≤ walk (fun y => |f y|) k x :=
    fun k => (abs_nonneg _).trans (walk_abs_le f k x)
  apply part1 f x R z (by show ‖z‖ < ‖z‖ + 1; linarith)
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((Real.summable_pow_div_factorial (R : ℝ)).mul_left C)
  · exact mul_nonneg (div_nonneg (hnn k) (Nat.cast_nonneg _)) (by positivity)
  · have hk := walk_le_const (fun y => |f y|) C hC k x
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hk (by positivity)

end OMA.S_mo_298252.Pf

theorem OMA.solution : type_of% @OMA.S_mo_298252.main := by
  exact ⟨fun f x R z hz hs => OMA.S_mo_298252.Pf.part1 f x R z hz hs,
    fun f hb x z => OMA.S_mo_298252.Pf.part2 f hb x z⟩
