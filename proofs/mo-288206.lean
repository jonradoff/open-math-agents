import OMAStatements.S_mo_288206

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology MatrixOrder
open Matrix

namespace OMA.P288206

open OMA.S_mo_288206

/-! Part 1 helpers -/

lemma p1_meas {Ω : Type*} [MeasurableSpace Ω] (X Y : ℕ → Ω → ℝ)
    (h : ∀ i, Measurable (X i) ∧ Measurable (Y i)) (n : ℕ) :
    Measurable (jointCoordinates X Y n) := by
  unfold jointCoordinates
  refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
  refine measurable_pi_iff.mpr fun i => ?_
  cases i with
  | inl i => exact (h i.val).1
  | inr i => exact (h i.val).2

lemma p1_psd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (Z : Ω → EuclideanSpace ℝ (Block n)) (hZ : Measurable Z)
    (hG : IsGaussian (μ.map Z)) :
    (covMatrix μ Z).PosSemidef := by
  classical
  have hLp : MemLp Z 2 μ := by
    have := hG
    exact (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mp
      IsGaussian.memLp_two_id
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [Matrix.conjTranspose_apply, covMatrix, covariance_comm]
  · intro x
    have hn := covarianceBilin_self_nonneg
      (μ := μ.map (fun ω => WithLp.toLp 2 (fun i => Z ω i))) (WithLp.toLp 2 x)
    rw [covarianceBilin_apply_pi (fun i => hLp.eval_piLp i)] at hn
    simpa [dotProduct, mulVec, covMatrix, Finset.mul_sum, mul_add, mul_assoc,
      mul_left_comm, mul_comm] using hn

lemma p1_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (Z : Ω → EuclideanSpace ℝ (Block n)) (hZ : Measurable Z)
    (hG : IsGaussian (μ.map Z)) :
    μ.map Z = multivariateGaussian (meanVector μ Z) (covMatrix μ Z) := by
  haveI := hG
  have hS := p1_psd μ Z hZ hG
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    ext i
    change (EuclideanSpace.proj i) (∫ x, x ∂μ.map Z) = ∫ ω, Z ω i ∂μ
    rw [← ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id]
    exact integral_map hZ.aemeasurable (by fun_prop)
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis
      (EuclideanSpace.basisFun (Block n) ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map]
    · rw [covarianceBilin_multivariateGaussian hS]
      simp [PiLp.inner_apply, Function.comp_def, covMatrix]
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact hZ.aemeasurable
    · exact IsGaussian.memLp_two_id

lemma p1_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ℕ → Ω → ℝ) (h : ∀ i, Measurable (X i) ∧ Measurable (Y i))
    (hs : ∀ᵐ ω ∂μ, Summable (fun i => (X i ω) ^ 2) ∧ Summable (fun i => (Y i ω) ^ 2))
    (t : ℝ) :
    Tendsto (fun n => ∫ ω, productPhase t (pairedSum (jointCoordinates X Y n ω)) ∂μ) atTop
      (𝓝 (∫ ω, productPhase t (∑' i, X i ω * Y i ω) ∂μ)) := by
  have hc : Continuous (productPhase t) := by
    unfold productPhase
    fun_prop
  have heq (n : ℕ) (ω : Ω) :
      pairedSum (jointCoordinates X Y n ω) = ∑ i : Fin n, X i ω * Y i ω := by
    rfl
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · intro n
    apply Measurable.aestronglyMeasurable
    apply hc.measurable.comp
    simp only [heq]
    exact Finset.measurable_sum _ (fun i _ => (h i).1.mul (h i).2)
  · exact integrable_const 1
  · intro n
    exact Filter.Eventually.of_forall (fun ω => by
      simp only [productPhase, Complex.norm_exp_ofReal_mul_I, le_refl])
  · filter_upwards [hs] with ω hω
    have hp : Summable (fun i => X i ω * Y i ω) := by
      apply Summable.of_norm_bounded (hω.1.add hω.2)
      intro i
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · nlinarith [sq_nonneg (X i ω + Y i ω), sq_nonneg (X i ω),
          sq_nonneg (Y i ω)]
      · nlinarith [sq_nonneg (X i ω - Y i ω), sq_nonneg (X i ω),
          sq_nonneg (Y i ω)]
    apply (hc.tendsto _).comp
    simpa only [heq, ← Fin.sum_univ_eq_sum_range] using hp.hasSum.tendsto_sum_nat


/-! Part 2 helpers -/

lemma p2_oneDim (c : ℝ) (hc : 0 ≤ c) :
    ∫ x, Real.exp (-(c * x ^ 2) / 2) ∂(gaussianReal 0 1) = (Real.sqrt (1 + c))⁻¹ := by
  have h1c : 0 < 1 + c := by linarith
  have hfun : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (-(c * x ^ 2) / 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + c) / 2) * x ^ 2) := by
    ext x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num), hfun, integral_const_mul,
    integral_gaussian, div_div_eq_mul_div, mul_comm Real.pi 2,
    Real.sqrt_div (by positivity)]
  have h2 : (0:ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h3 : (0:ℝ) < Real.sqrt (1 + c) := Real.sqrt_pos.mpr h1c
  field_simp

lemma p2_det_eig {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsHermitian) (s : ℝ) :
    Matrix.det (1 + s • C) = ∏ i, (1 + s * hC.eigenvalues i) := by
  classical
  let U : Matrix (Fin n) (Fin n) ℝ := hC.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal hC.eigenvalues
  have hU : U * star U = 1 :=
    Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hspec : C = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hC.spectral_theorem
  have hconj : 1 + s • C = U * (1 + s • D) * star U := by
    rw [mul_add, add_mul, mul_one, hU, Matrix.mul_smul, Matrix.smul_mul, ← hspec]
  have hdet : det U * det (star U) = 1 := by
    rw [← det_mul, hU, det_one]
  have hdiag : 1 + s • D = diagonal (fun i => 1 + s * hC.eigenvalues i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D]
    · simp [D, h]
  rw [hconj, det_mul, det_mul]
  calc
    det U * det (1 + s • D) * det (star U) =
        (det U * det (star U)) * det (1 + s • D) := by ring
    _ = det (1 + s • D) := by rw [hdet, one_mul]
    _ = ∏ i, (1 + s * hC.eigenvalues i) := by rw [hdiag, det_diagonal]


lemma p2_quad_eig {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsHermitian) (x : Fin n → ℝ) :
    (∑ i, x i • hC.eigenvectorBasis i) ⬝ᵥ C *ᵥ (∑ i, x i • hC.eigenvectorBasis i) =
      ∑ i, hC.eigenvalues i * x i ^ 2 := by
  classical
  have hd (i j : Fin n) :
      (hC.eigenvectorBasis i : Fin n → ℝ) ⬝ᵥ
        (hC.eigenvectorBasis j : Fin n → ℝ) = if j = i then 1 else 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      hC.eigenvectorBasis.inner_eq_ite j i
  simp only [WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, hC.mulVec_eigenvectorBasis,
    sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hd,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma p2_std {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef) (s : ℝ) (hs : 0 ≤ s) :
    ∫ g, Real.exp (-(s * (g ⬝ᵥ C *ᵥ g)) / 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      (Real.sqrt (Matrix.det (1 + s • C)))⁻¹ := by
  classical
  let b := hC.1.eigenvectorBasis
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  rw [integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by
      unfold dotProduct Matrix.mulVec
      fun_prop))]
  have hq (x : Fin n → ℝ) :
      ((∑ i, x i • b i) : EuclideanSpace ℝ (Fin n)) ⬝ᵥ
        C *ᵥ ((∑ i, x i • b i) : EuclideanSpace ℝ (Fin n)) =
        ∑ i, hC.1.eigenvalues i * x i ^ 2 := by
    simpa [b] using p2_quad_eig C hC.1 x
  simp_rw [hq]
  have he (x : Fin n → ℝ) :
      Real.exp (-(s * ∑ i, hC.1.eigenvalues i * x i ^ 2) / 2) =
        ∏ i, Real.exp (-((s * hC.1.eigenvalues i) * x i ^ 2) / 2) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div, mul_assoc]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod
    (fun i x => Real.exp (-((s * hC.1.eigenvalues i) * x ^ 2) / 2))]
  simp_rw [p2_oneDim _ (mul_nonneg hs (hC.eigenvalues_nonneg _))]
  rw [p2_det_eig C hC.1 s,
    Real.sqrt_prod _ (fun i _ => add_nonneg zero_le_one
      (mul_nonneg hs (hC.eigenvalues_nonneg i))), Finset.prod_inv_distrib]


lemma p2_conj_psd {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
  have hs : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hh : (CFC.sqrt A)ᴴ = CFC.sqrt A := hs.1
  have h1 := hB.conjTranspose_mul_mul_same (CFC.sqrt A)
  rwa [hh] at h1

lemma p2_det {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (s : ℝ) :
    Matrix.det (1 + s • (A * B)) = Matrix.det (1 + s • (CFC.sqrt A * B * CFC.sqrt A)) := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  calc Matrix.det (1 + s • (A * B))
      = Matrix.det (1 + (s • CFC.sqrt A) * (CFC.sqrt A * B)) := by
        conv_lhs => rw [← hsq]
        rw [smul_mul_assoc, mul_assoc]
    _ = Matrix.det (1 + (CFC.sqrt A * B) * (s • CFC.sqrt A)) := Matrix.det_one_add_mul_comm _ _
    _ = Matrix.det (1 + s • (CFC.sqrt A * B * CFC.sqrt A)) := by rw [mul_smul_comm]

lemma p2_reduce {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (s : ℝ) :
    ∫ x, Real.exp (-(s * (x ⬝ᵥ B *ᵥ x)) / 2) ∂(multivariateGaussian 0 A) =
      ∫ g, Real.exp (-(s * (g ⬝ᵥ (CFC.sqrt A * B * CFC.sqrt A) *ᵥ g)) / 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hT : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    have hs : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
    have h2 : (CFC.sqrt A).IsSymm := by simpa using hs.1
    exact h2
  have key : ∀ v : Fin n → ℝ, (CFC.sqrt A *ᵥ v) ⬝ᵥ (B *ᵥ (CFC.sqrt A *ᵥ v)) =
      v ⬝ᵥ ((CFC.sqrt A * B * CFC.sqrt A) *ᵥ v) := by
    intro v
    have e1 : CFC.sqrt A *ᵥ v = v ᵥ* CFC.sqrt A := by
      rw [← vecMul_transpose, hT]
    rw [mulVec_mulVec, e1, ← dotProduct_mulVec, mulVec_mulVec, mul_assoc]
  rw [multivariateGaussian, integral_map (by fun_prop) (by fun_prop)]
  congr 1
  ext g
  simp only [zero_add]
  have hk := key g.ofLp
  simp only [mulVec_mulVec] at hk
  simp [hk]

lemma p2_fubini {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosSemidef) (t : ℝ) :
    (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        productPhase t (∑ i, z.1 i * z.2 i)
        ∂((multivariateGaussian 0 A).prod (multivariateGaussian 0 B))) =
      ∫ x, ((Real.exp (-(t ^ 2 * (x ⬝ᵥ B *ᵥ x)) / 2) : ℝ) : ℂ) ∂(multivariateGaussian 0 A) := by
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      productPhase t (∑ i, z.1 i * z.2 i)) := by
    unfold productPhase
    fun_prop
  have hi : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      productPhase t (∑ i, z.1 i * z.2 i))
      ((multivariateGaussian 0 A).prod (multivariateGaussian 0 B)) := by
    apply (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      simp only [productPhase, Complex.norm_exp_ofReal_mul_I, le_refl]
  rw [MeasureTheory.integral_prod _ hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hp : (∫ y, productPhase t (∑ i, x i * y i) ∂(multivariateGaussian 0 B)) =
      charFun (multivariateGaussian 0 B) (t • x) := by
    rw [charFun_apply]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    unfold productPhase
    congr 2
    simp [PiLp.inner_apply, Finset.mul_sum, mul_assoc, mul_comm]
  dsimp only at ⊢
  rw [hp, charFun_multivariateGaussian hB]
  have hq : (t • x) ⬝ᵥ B *ᵥ (t • x) = t ^ 2 * (x ⬝ᵥ B *ᵥ x) := by
    change (t • (fun i => x i)) ⬝ᵥ B *ᵥ (t • (fun i => x i)) = _
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  simp only [WithLp.ofLp_smul] at hq ⊢
  rw [hq, Complex.ofReal_exp]
  congr 1
  simp [neg_div]

/-! Part 3 helpers -/

lemma p3_fourth : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have he (x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2))
      (x * Real.exp (x ^ 2 / 2)) x := by
    convert (((hasDerivAt_id x).fun_pow 2).div_const 2).exp using 1 <;> simp only [id_eq] <;> ring
  have h1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => t * Real.exp (t ^ 2 / 2) := by
    funext x
    exact (he x).deriv
  have h2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    funext x
    convert ((hasDerivAt_id x).fun_mul (he x)).deriv using 1 <;> simp only [id_eq] <;> ring
  have h3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    funext x
    convert (((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).fun_pow 2)).fun_mul
      (he x)).deriv using 1 <;> simp only [id_eq] <;> ring
  have h4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) 0 = 3 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 3).add
      ((hasDerivAt_id (0 : ℝ)).fun_pow 3)).fun_mul (he 0)).deriv
    simpa using h
  have hm := iteratedDeriv_mgf_zero
    (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 4
  simp only [Pi.pow_apply] at hm
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [NNReal.coe_one, zero_mul, one_mul, zero_add]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h1, h2, h3, h4]

lemma p3_map : standardPair.map signedCopy = gaussianReal 0 1 := by
  have hmeas : Measurable signedCopy := by
    unfold signedCopy
    exact Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_fst.neg
  ext s hs
  rw [Measure.map_apply hmeas hs, standardPair, Measure.prod_apply_symm (hmeas hs)]
  have hy : ∀ y : ℝ, (gaussianReal 0 1) ((fun x => (x, y)) ⁻¹' (signedCopy ⁻¹' s)) =
      gaussianReal 0 1 s := by
    intro y
    by_cases hy : 0 ≤ y
    · congr 1
      ext x
      simp [signedCopy, hy]
    · have e : (fun x => (x, y)) ⁻¹' (signedCopy ⁻¹' s) = (fun x : ℝ => -x) ⁻¹' s := by
        ext x
        simp [signedCopy, hy]
      rw [e, ← Measure.map_apply measurable_neg hs, gaussianReal_map_neg, neg_zero]
  simp_rw [hy]
  simp

namespace CodexW61017

lemma sign_mean :
    (∫ y : ℝ, (if 0 ≤ y then (1 : ℝ) else -1) ∂gaussianReal 0 1) = 0 := by
  let s : ℝ → ℝ := fun y => if 0 ≤ y then 1 else -1
  have hs : Measurable s :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  have hn : ∀ᵐ y ∂gaussianReal 0 1, y ≠ (0 : ℝ) :=
    @Measure.ae_ne ℝ _ (gaussianReal 0 1)
      (nullSingletonClass_gaussianReal (by norm_num)) 0
  have he : (∫ y, s y ∂gaussianReal 0 1) =
      ∫ y, s (-y) ∂gaussianReal 0 1 := by
    have hm := integral_map_of_stronglyMeasurable
      (μ := gaussianReal 0 1) measurable_neg hs.stronglyMeasurable
    simpa only [gaussianReal_map_neg, neg_zero] using hm
  have ho : (∫ y, s (-y) ∂gaussianReal 0 1) =
      -(∫ y, s y ∂gaussianReal 0 1) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hn] with y hy
    dsimp [s]
    by_cases h : 0 ≤ y
    · have hpos : 0 < y := lt_of_le_of_ne h (Ne.symm hy)
      simp [h, not_le.mpr (neg_neg_of_pos hpos)]
    · have hneg : 0 ≤ -y := le_of_lt (neg_pos.mpr (lt_of_not_ge h))
      simp [h, hneg]
  change (∫ y, s y ∂gaussianReal 0 1) = 0
  linarith

end CodexW61017

lemma p3_cov1 : covariance Prod.fst signedCopy standardPair = 0 := by
  have hs : Measurable signedCopy := by
    unfold signedCopy
    exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
      measurable_fst measurable_fst.neg
  have hf : (∫ w : ℝ × ℝ, w.1 ∂standardPair) = 0 := by
    change (∫ w : ℝ × ℝ, (fun x : ℝ => x) w.1
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = 0
    rw [integral_fun_fst (fun x : ℝ => x), integral_id_gaussianReal, smul_zero]
  have hg : (∫ w, signedCopy w ∂standardPair) = 0 := by
    have hm := integral_map_of_stronglyMeasurable (μ := standardPair)
      hs (measurable_id.stronglyMeasurable : StronglyMeasurable (fun x : ℝ => x))
    rw [p3_map] at hm
    dsimp only [id] at hm
    rw [integral_id_gaussianReal] at hm
    exact hm.symm
  rw [covariance, hf, hg]
  simp only [sub_zero]
  calc
    (∫ w : ℝ × ℝ, w.1 * signedCopy w ∂standardPair) =
        ∫ w : ℝ × ℝ, w.1 ^ 2 * (if 0 ≤ w.2 then (1 : ℝ) else -1)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      apply integral_congr_ae
      filter_upwards [] with w
      unfold signedCopy
      split_ifs <;> ring
    _ = (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) *
        (∫ y : ℝ, (if 0 ≤ y then (1 : ℝ) else -1) ∂gaussianReal 0 1) :=
      integral_prod_mul (fun x : ℝ => x ^ 2)
        (fun y : ℝ => if 0 ≤ y then (1 : ℝ) else -1)
    _ = 0 := by rw [CodexW61017.sign_mean, mul_zero]

lemma p3_cov2 : covariance Prod.fst Prod.snd standardPair = 0 := by
  unfold standardPair
  have h1 : MemLp (fun ω : ℝ × ℝ => ω.1) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (measurePreserving_fst)
  have h2 : MemLp (fun ω : ℝ × ℝ => ω.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (measurePreserving_snd)
  exact (indepFun_prod (X := fun x : ℝ => x) (Y := fun y : ℝ => y) measurable_id
    measurable_id).covariance_eq_zero h1 h2

lemma p3_m4 : (∫ w, (w.1 * signedCopy w) ^ 2 ∂standardPair) = 3 := by
  have hw : ∀ w : ℝ × ℝ, (w.1 * signedCopy w) ^ 2 = w.1 ^ 4 * (fun _ : ℝ => (1:ℝ)) w.2 := by
    intro w; unfold signedCopy; split_ifs <;> ring
  simp_rw [hw]
  unfold standardPair
  rw [integral_prod_mul (fun x : ℝ => x ^ 4) (fun _ : ℝ => (1:ℝ)), p3_fourth]
  simp

lemma p3_m2 : (∫ w, (w.1 * w.2) ^ 2 ∂standardPair) = 1 := by
  have h2 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    rw [← variance_of_integral_eq_zero aemeasurable_id' (by simp [integral_id_gaussianReal])]
    simp [variance_fun_id_gaussianReal]
  unfold standardPair
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x : ℝ => x ^ 2) (fun y : ℝ => y ^ 2), h2]
  norm_num

end OMA.P288206

open OMA.S_mo_288206 OMA.P288206 in
theorem OMA.solution : type_of% @OMA.S_mo_288206.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ μ _ X Y hm hs hG
    have hJ : ∀ n, Measurable (jointCoordinates X Y n) := fun n => p1_meas X Y hm n
    have hlaw : ∀ n, μ.map (jointCoordinates X Y n) =
        multivariateGaussian (meanVector μ (jointCoordinates X Y n))
          (covMatrix μ (jointCoordinates X Y n)) := fun n => p1_law μ _ (hJ n) (hG n)
    have hpc : ∀ m, Continuous (fun z : EuclideanSpace ℝ (Block m) => pairedSum z) := by
      intro m; unfold pairedSum; fun_prop
    dsimp only
    refine ⟨?_, ?_⟩
    · intro n
      rw [← hlaw n, Measure.map_map (hpc n).measurable (hJ n)]
      rfl
    · intro t
      have hcont : Continuous (fun z : ℝ => productPhase t z) := by
        unfold productPhase; fun_prop
      have : ∀ n, ∫ z, productPhase t (pairedSum z) ∂(multivariateGaussian
          (meanVector μ (jointCoordinates X Y n)) (covMatrix μ (jointCoordinates X Y n))) =
          ∫ ω, productPhase t (pairedSum (jointCoordinates X Y n ω)) ∂μ := by
        intro n
        rw [← hlaw n, integral_map (hJ n).aemeasurable]
        exact (hcont.comp (hpc n)).aestronglyMeasurable
      simp only [this]
      exact p1_tendsto μ X Y hm hs t
  · intro n A B hA hB t
    rw [p2_fubini A B hB t, integral_complex_ofReal, p2_reduce A B hA (t ^ 2),
      p2_std _ (p2_conj_psd A B hA hB) (t ^ 2) (sq_nonneg t), ← p2_det A B hA]
    unfold centeredIndependentCF
    push_cast
    rfl
  · exact ⟨p3_map, p3_cov1, p3_cov2, p3_m4, p3_m2⟩
