import OMAStatements.S_mo_332325

/-!
mo-332325 (pending statement): the variance of the largest coordinate of `X ~ N(μ, S)` is at most `tr S`.

Route: `Var Y ≤ E (Y - c)²` for every constant `c`; take `c = max μ`. The maximum is `1`-Lipschitz for the
sup norm, so `(max x - max μ)² ≤ max_i (xᵢ - μᵢ)² ≤ ∑ᵢ (xᵢ - μᵢ)²`, and `E ∑ᵢ (Xᵢ - μᵢ)² = ∑ᵢ Sᵢᵢ = tr S`.
-/

namespace Max332325

open MeasureTheory ProbabilityTheory

/-- The maximum is `1`-Lipschitz from the Euclidean norm: `(max x - max y)² ≤ ∑ (xᵢ - yᵢ)²`. -/
theorem sup_sub_sq_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    (OMA.S_mo_332325.coordinateMax x - OMA.S_mo_332325.coordinateMax y) ^ 2 ≤
      ∑ i, (x i - y i) ^ 2 := by
  set R := Real.sqrt (∑ i, (x i - y i) ^ 2) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hcoord : ∀ i, |x i - y i| ≤ R := fun i => by
    rw [hR]
    apply Real.abs_le_sqrt
    exact Finset.single_le_sum (f := fun j => (x j - y j) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h1 : OMA.S_mo_332325.coordinateMax x ≤ OMA.S_mo_332325.coordinateMax y + R := by
    unfold OMA.S_mo_332325.coordinateMax
    apply Finset.sup'_le
    intro i _
    have h3 := Finset.le_sup' (fun j => y j) (Finset.mem_univ i)
    have h4 := (abs_le.mp (hcoord i)).2
    simp only at h3
    linarith
  have h2 : OMA.S_mo_332325.coordinateMax y ≤ OMA.S_mo_332325.coordinateMax x + R := by
    unfold OMA.S_mo_332325.coordinateMax
    apply Finset.sup'_le
    intro i _
    have h3 := Finset.le_sup' (fun j => x j) (Finset.mem_univ i)
    have h4 := (abs_le.mp (hcoord i)).1
    simp only at h3
    linarith
  have habs : |OMA.S_mo_332325.coordinateMax x - OMA.S_mo_332325.coordinateMax y| ≤ R :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc (OMA.S_mo_332325.coordinateMax x - OMA.S_mo_332325.coordinateMax y) ^ 2
      = |OMA.S_mo_332325.coordinateMax x - OMA.S_mo_332325.coordinateMax y| ^ 2 := (sq_abs _).symm
    _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = ∑ i, (x i - y i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- `Var Y ≤ E (Y - c)²` for every constant `c`. -/
theorem variance_le_integral_sq_sub {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : MemLp f 2 ν) (c : ℝ) :
    variance f ν ≤ ∫ ω, (f ω - c) ^ 2 ∂ν := by
  have hm : AEStronglyMeasurable f ν := hf.aestronglyMeasurable
  rw [← variance_sub_const hm c]
  have h := variance_le_expectation_sq (μ := ν) (X := fun ω => f ω - c)
    (hm.sub aestronglyMeasurable_const)
  simpa [Pi.pow_apply] using h

/-- The largest coordinate is square integrable under a multivariate Gaussian. -/
theorem memLp_max {d : ℕ} (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    MemLp (OMA.S_mo_332325.coordinateMax (d := d)) 2 (multivariateGaussian μ S) := by
  have hc : Continuous (OMA.S_mo_332325.coordinateMax (d := d)) := by
    unfold OMA.S_mo_332325.coordinateMax
    exact Continuous.finset_sup'_apply Finset.univ_nonempty
      (fun i _ => PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) i)
  refine (IsGaussian.memLp_two_id (μ := multivariateGaussian μ S)).of_le
    hc.aestronglyMeasurable ?_
  apply ae_of_all
  intro x
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => x i)
  change ‖Finset.univ.sup' Finset.univ_nonempty (fun i => x i)‖ ≤ ‖x‖
  rw [hi]
  exact PiLp.norm_apply_le x i

/-- `E ∑ᵢ (Xᵢ - μᵢ)² = tr S`. -/
theorem integral_sum_sq {d : ℕ} (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hS : S.PosSemidef) :
    ∫ x, ∑ i, (x i - μ i) ^ 2 ∂(multivariateGaussian μ S) = Matrix.trace S := by
  have hcoord (i : Fin (d + 1)) :
      MemLp (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x i) 2
        (multivariateGaussian μ S) := by
    have hid : MemLp id 2 (multivariateGaussian μ S) := IsGaussian.memLp_two_id
    exact hid.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hmean (i : Fin (d + 1)) :
      (∫ x, x i ∂(multivariateGaussian μ S)) = μ i := by
    change (∫ x, (EuclideanSpace.proj i) x ∂(multivariateGaussian μ S)) = μ i
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
    rfl
  rw [integral_finsetSum]
  · change (∑ i, ∫ x, (x i - μ i) ^ 2 ∂(multivariateGaussian μ S)) = ∑ i, S i i
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hmean i, ← variance_eq_integral (by fun_prop),
      variance_eval_multivariateGaussian hS]
  · intro i hi
    exact ((hcoord i).sub (memLp_const (μ i))).integrable_sq

/-- Integrability of `∑ᵢ (Xᵢ - μᵢ)²`. -/
theorem integrable_sum_sq {d : ℕ} (μ : EuclideanSpace ℝ (Fin (d + 1)))
    (S : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ∑ i, (x i - μ i) ^ 2)
      (multivariateGaussian μ S) := by
  apply integrable_finsetSum
  intro i hi
  have hcoord : MemLp (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x i) 2
      (multivariateGaussian μ S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id (μ := multivariateGaussian μ S))
  exact (hcoord.sub (memLp_const (μ i))).integrable_sq

end Max332325

open MeasureTheory ProbabilityTheory Max332325 in
theorem OMA.solution : type_of% @OMA.S_mo_332325.main := by
  intro d μ S hS
  have hL := memLp_max μ S
  calc variance (OMA.S_mo_332325.coordinateMax (d := d)) (multivariateGaussian μ S)
      ≤ ∫ x, (OMA.S_mo_332325.coordinateMax x - OMA.S_mo_332325.coordinateMax μ) ^ 2
          ∂(multivariateGaussian μ S) := variance_le_integral_sq_sub hL _
    _ ≤ ∫ x, ∑ i, (x i - μ i) ^ 2 ∂(multivariateGaussian μ S) := by
        apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (integrable_sum_sq μ S)
        exact ae_of_all _ fun x => sup_sub_sq_le x μ
    _ = Matrix.trace S := integral_sum_sq μ S hS
