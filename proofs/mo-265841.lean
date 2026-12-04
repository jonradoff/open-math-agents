import OMAStatements.S_mo_265841

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction
open scoped NNReal ENNReal

namespace OMA.S_mo_265841.Pf

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Lipschitz functions on a bounded space are bounded. -/
lemma lip_bound {C : ℝ} (hC : ∀ x y : E, dist x y ≤ C) {f : E → ℝ}
    (hf : LipschitzWith 1 f) (x₀ x : E) : |f x| ≤ |f x₀| + C := by
  have h1 : dist (f x) (f x₀) ≤ dist x x₀ := by
    have := hf.dist_le_mul x x₀
    simpa using this
  have h2 := hC x x₀
  rw [Real.dist_eq] at h1
  have h3 := abs_sub_abs_le_abs_sub (f x) (f x₀)
  linarith

lemma int_abs_le (m : Measure E) [IsProbabilityMeasure m] (f : E → ℝ) (B : ℝ)
    (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂m| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := m) (f := f) (C := B)
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hB x))
  simpa [Real.norm_eq_abs] using this

lemma bnd3 {a b c A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - (b + c)| ≤ A + (B + |c|) := by
  have hc1 := le_abs_self c
  have hc2 := neg_abs_le c
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

lemma bnd_mul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma gnorm (g : E →ᵇ ℝ≥0) (x : E) : |(g x : ℝ)| ≤ (nndist g 0 : ℝ) := by
  simpa only [abs_of_nonneg (g x).coe_nonneg] using
    (NNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound g x))

/-- Integration of a bounded continuous function on `E × E` is continuous in the measure. -/
lemma cont_int [SecondCountableTopology E] (G : E × E → ℝ) (hG : Continuous G)
    (B : ℝ) (hB : ∀ p, |G p| ≤ B) :
    Continuous fun μ : ProbabilityMeasure (E × E) => ∫ p, G p ∂(μ : Measure (E × E)) := by
  let G' : (E × E) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨G, hG⟩ (2 * B) (fun x y => by
    have h1 := hB x
    have h2 := hB y
    rw [Real.dist_eq]
    simp only [ContinuousMap.coe_mk]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith)
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction G'

/-- The Feller property makes `x ↦ ∫ f d(π x)` continuous for bounded continuous `f`. -/
lemma feller_cont (π : Kernel E E) [IsMarkovKernel π] (hπ : Continuous (kernelProbability π))
    (f : E → ℝ) (hf : Continuous f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    Continuous fun x => ∫ y, f y ∂(π x) := by
  let f' : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * B) (fun x y => by
    have h1 := hB x
    have h2 := hB y
    rw [Real.dist_eq]
    simp only [ContinuousMap.coe_mk]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith)
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f').comp hπ

/-- Testing against nonnegative bounded continuous functions controls integrals over closed sets. -/
lemma setIntegral_closed_nonpos (ν : Measure E) [IsFiniteMeasure ν] (h : E → ℝ)
    (hh : Integrable h ν) (H : ∀ g : E →ᵇ ℝ≥0, ∫ x, (g x : ℝ) * h x ∂ν ≤ 0)
    (F : Set E) (hF : IsClosed F) : ∫ x in F, h x ∂ν ≤ 0 := by
  have hδ : ∀ n : ℕ, 0 < (1 : ℝ) / (n + 1) := by
    intro n
    positivity
  let g : ℕ → E →ᵇ ℝ≥0 := fun n => thickenedIndicator (hδ n) F
  have hlim : ∀ x, Tendsto (fun n => (g n x : ℝ) * h x) atTop
      (𝓝 (F.indicator h x)) := by
    intro x
    have ht := tendsto_pi_nhds.mp
      (thickenedIndicator_tendsto_indicator_closure hδ
        tendsto_one_div_add_atTop_nhds_zero_nat F) x
    rw [hF.closure_eq] at ht
    have ht' := ((NNReal.continuous_coe.tendsto _).comp ht).mul_const (h x)
    by_cases hx : x ∈ F <;> simpa [g, hx] using ht'
  have hb : ∀ n x, ‖(g n x : ℝ) * h x‖ ≤ ‖h x‖ := by
    intro n x
    have hg : (g n x : ℝ) ≤ 1 := by
      dsimp [g]
      exact_mod_cast thickenedIndicator_le_one (hδ n) F x
    rw [norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hg
  have ht : Tendsto (fun n => ∫ x, (g n x : ℝ) * h x ∂ν) atTop
      (𝓝 (∫ x, F.indicator h x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖h x‖)
    · intro n
      exact (NNReal.continuous_coe.comp (g n).continuous).aestronglyMeasurable.mul
        hh.aestronglyMeasurable
    · exact hh.norm
    · intro n
      exact Filter.Eventually.of_forall (hb n)
    · exact Filter.Eventually.of_forall hlim
  rw [integral_indicator hF.measurableSet] at ht
  exact le_of_tendsto' ht (fun n => H (g n))

/-- Testing against nonnegative bounded continuous functions determines the sign a.e. -/
lemma ae_nonpos_of_test (ν : Measure E) [IsFiniteMeasure ν] (h : E → ℝ) (hm : Measurable h)
    (hh : Integrable h ν) (H : ∀ g : E →ᵇ ℝ≥0, ∫ x, (g x : ℝ) * h x ∂ν ≤ 0) :
    ∀ᵐ x ∂ν, h x ≤ 0 := by
  by_contra hne
  have hs : MeasurableSet {x | 0 < h x} := measurableSet_lt measurable_const hm
  have h0 : ν {x | 0 < h x} ≠ 0 := by
    intro h0
    apply hne
    rw [ae_iff]
    simpa [not_le] using h0
  obtain ⟨F, hFs, hFc, hFpos⟩ :=
    hs.exists_lt_isClosed_of_ne_top (measure_ne_top _ _) (pos_iff_ne_zero.2 h0)
  have hnn : 0 ≤ᵐ[ν.restrict F] h := by
    filter_upwards [ae_restrict_mem hFc.measurableSet] with x hx
    exact le_of_lt (hFs hx)
  have hint : 0 < ∫ x in F, h x ∂ν := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hh.integrableOn]
    have : Function.support h ∩ F = F := by
      ext x
      constructor
      · exact fun hx => hx.2
      · intro hx
        exact ⟨(hFs hx).ne', hx⟩
    rw [this]
    exact hFpos
  have := setIntegral_closed_nonpos ν h hh H F hFc
  linarith

/-- A countable family of 1-Lipschitz functions approximating every 1-Lipschitz function
pointwise with a uniform bound (McShane extensions with rational values on a dense sequence). -/
lemma lip_approx [TopologicalSpace.SeparableSpace E] [Nonempty E] {C : ℝ}
    (hC : ∀ x y : E, dist x y ≤ C) :
    ∃ F : ℕ → E → ℝ, (∀ n, LipschitzWith 1 (F n)) ∧ ∀ f : E → ℝ, LipschitzWith 1 f →
      ∃ u : ℕ → ℕ, ∃ B : ℝ, (∀ k x, |F (u k) x| ≤ B) ∧
        ∀ x, Tendsto (fun k => F (u k) x) atTop (𝓝 (f x)) := by
  classical
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq E
  let G : (Σ n : ℕ, Fin (n + 1) → ℚ) → E → ℝ := fun a x =>
    Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (a.1 + 1) => (a.2 i : ℝ) + dist x (D i))
  have hGlip : ∀ a, LipschitzWith 1 (G a) := by
    rintro ⟨n, q⟩
    apply LipschitzWith.of_le_add
    intro x y
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.univ) Finset.univ_nonempty
      (fun i : Fin (n + 1) => (q i : ℝ) + dist y (D i))
    have hx := Finset.inf'_le
      (fun i : Fin (n + 1) => (q i : ℝ) + dist x (D i)) hi
    change G ⟨n, q⟩ x ≤ G ⟨n, q⟩ y + dist x y
    change G ⟨n, q⟩ x ≤ (q i : ℝ) + dist x (D i) at hx
    change G ⟨n, q⟩ y = (q i : ℝ) + dist y (D i) at heq
    have ht := dist_triangle x y (D i)
    linarith
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n : ℕ, Fin (n + 1) → ℚ)
  refine ⟨fun m => G (e m), fun m => hGlip (e m), ?_⟩
  intro f hf
  have hfl : ∀ x y, f x ≤ f y + dist x y := by
    intro x y
    simpa using hf.le_add_mul x y
  have hqex : ∀ n : ℕ, ∀ i : Fin (n + 1),
      ∃ q : ℚ, f (D i) < (q : ℝ) ∧ (q : ℝ) < f (D i) + 1 / ((n : ℝ) + 1) := by
    intro n i
    apply exists_rat_btwn
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose q hq using hqex
  have huex : ∀ n : ℕ, ∃ m, e m = ⟨n, q n⟩ := fun n => he ⟨n, q n⟩
  choose u hu using huex
  have huG : ∀ n x, G (e (u n)) x = G ⟨n, q n⟩ x := by
    intro n x
    rw [hu n]
  have hlo : ∀ n x, f x ≤ G ⟨n, q n⟩ x := by
    intro n x
    apply Finset.le_inf'
    intro i hi
    have h₁ := hfl x (D i)
    have h₂ := (hq n i).1
    linarith
  have hhi : ∀ n x (i : Fin (n + 1)),
      G ⟨n, q n⟩ x ≤ (q n i : ℝ) + dist x (D i) := by
    intro n x i
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have hC0 : 0 ≤ C := by simpa using hC (D 0) (D 0)
  refine ⟨u, |f (D 0)| + C + 1, ?_, ?_⟩
  · intro n x
    change |G (e (u n)) x| ≤ |f (D 0)| + C + 1
    rw [huG]
    apply abs_le.mpr
    have hb := lip_bound hC hf (D 0) x
    have hb' := (abs_le.mp hb).1
    have hupper := hhi n x 0
    have hq0 := (hq n 0).2
    have hd := hC x (D 0)
    have hδ : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hab := le_abs_self (f (D 0))
    have hlow := hlo n x
    simp only [Fin.val_zero] at hupper hq0
    constructor <;> linarith
  · intro x
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨i, hi⟩ := hD.exists_dist_lt x (by linarith : 0 < ε / 4)
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (by linarith)
    refine ⟨max i N, ?_⟩
    intro n hn
    have hin : i < n + 1 := by omega
    let j : Fin (n + 1) := ⟨i, hin⟩
    have hupper := hhi n x j
    have hqj := (hq n j).2
    have hfx := hfl (D i) x
    rw [dist_comm (D i) x] at hfx
    have hnN : N ≤ n := le_trans (le_max_right _ _) hn
    have hδ := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hδ
    have hj : (j : ℕ) = i := rfl
    simp only [hj] at hupper hqj
    change dist (G (e (u n)) x) (f x) < ε
    rw [huG, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlo n x))]
    linarith

/-- The Kantorovich-type inequality for all 1-Lipschitz functions follows from a countable
family. -/
lemma countable_lip [TopologicalSpace.SeparableSpace E] [Nonempty E] {C : ℝ}
    (hC : ∀ x y : E, dist x y ≤ C) :
    ∃ F : ℕ → E → ℝ, (∀ n, LipschitzWith 1 (F n)) ∧ ∀ f : E → ℝ, LipschitzWith 1 f →
      ∀ (ν ν' : Measure E), IsProbabilityMeasure ν → IsProbabilityMeasure ν' → ∀ c : ℝ,
        (∀ n, ∫ x, F n x ∂ν - ∫ x, F n x ∂ν' ≤ c) → ∫ x, f x ∂ν - ∫ x, f x ∂ν' ≤ c := by
  obtain ⟨F, hFl, hFa⟩ := lip_approx hC
  refine ⟨F, hFl, fun f hf ν ν' hν hν' c hc => ?_⟩
  obtain ⟨u, B, hB, hlim⟩ := hFa f hf
  have key : ∀ (m : Measure E), IsProbabilityMeasure m →
      Tendsto (fun k => ∫ x, F (u k) x ∂m) atTop (𝓝 (∫ x, f x ∂m)) := by
    intro m hm
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun k => ((hFl (u k)).continuous.measurable).aestronglyMeasurable) (integrable_const B)
      (fun k => Filter.Eventually.of_forall (fun x => ?_)) (Filter.Eventually.of_forall hlim)
    simpa [Real.norm_eq_abs] using hB k x
  exact le_of_tendsto' ((key ν hν).sub (key ν' hν')) (fun k => hc (u k))

/-- Integrating a function of the first coordinate against a composition-product. -/
lemma int_fst_compProd (μ₁ : Measure E) [IsProbabilityMeasure μ₁] (K : Kernel E E)
    [IsMarkovKernel K] (a : E → ℝ) (ha : Measurable a) (A : ℝ) (hA : ∀ x, |a x| ≤ A) :
    ∫ p, a p.1 ∂(μ₁ ⊗ₘ K) = ∫ x, a x ∂μ₁ := by
  have hint : Integrable (fun p : E × E => a p.1) (μ₁ ⊗ₘ K) := by
    refine Integrable.of_bound (ha.comp measurable_fst).aestronglyMeasurable A
      (Filter.Eventually.of_forall (fun p => ?_))
    simpa [Real.norm_eq_abs] using hA p.1
  rw [Measure.integral_compProd hint]
  simp

/-- The test integral against a composition-product. -/
lemma int_compProd_test (μ₁ : Measure E) [IsProbabilityMeasure μ₁] (K : Kernel E E)
    [IsMarkovKernel K] (a b c : E → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (A B D : ℝ) (hA : ∀ x, |a x| ≤ A) (hB : ∀ x, |b x| ≤ B)
    (hD : ∀ x, |c x| ≤ D) :
    ∫ p, a p.1 * (b p.2 - c p.1) ∂(μ₁ ⊗ₘ K) = ∫ x, a x * (∫ y, b y ∂(K x) - c x) ∂μ₁ := by
  have hint : Integrable (fun p : E × E => a p.1 * (b p.2 - c p.1)) (μ₁ ⊗ₘ K) := by
    refine Integrable.of_bound ((ha.comp measurable_fst).mul
      ((hb.comp measurable_snd).sub (hc.comp measurable_fst))).aestronglyMeasurable (A * (B + D))
      (Filter.Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs]
    have h2 : |b p.2 - c p.1| ≤ B + D := by
      have hb2 := hB p.2
      have hc2 := hD p.1
      rw [abs_le] at hb2 hc2 ⊢
      constructor <;> linarith
    exact bnd_mul (hA p.1) h2
  rw [Measure.integral_compProd hint]
  congr 1
  ext x
  show ∫ y, a x * (b y - c x) ∂(K x) = a x * (∫ y, b y ∂(K x) - c x)
  have hbint : Integrable b (K x) := Integrable.of_bound hb.aestronglyMeasurable B
    (Filter.Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hB y))
  rw [integral_const_mul, integral_sub hbint (integrable_const _), integral_const]
  simp

/-- The test-function description of the admissible set. -/
def Tests (θ : ProbabilityMeasure E) (π : Kernel E E) (ε : ℝ) (μ : Measure (E × E)) : Prop :=
  (∀ f : E → ℝ, LipschitzWith 1 f → ∫ p, f p.1 ∂μ - ∫ x, f x ∂(θ : Measure E) ≤ ε) ∧
  (∀ f : E → ℝ, LipschitzWith 1 f → ∀ g : E →ᵇ ℝ≥0,
    ∫ p, (g p.1 : ℝ) * (f p.2 - (∫ y, f y ∂(π p.1) + ε)) ∂μ ≤ 0)

lemma adm_sub [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {C : ℝ}
    (hC : ∀ x y : E, dist x y ≤ C) (ε : ℝ) (θ : ProbabilityMeasure E)
    (π : Kernel E E) [IsMarkovKernel π] (μ : ProbabilityMeasure (E × E))
    (hμ : μ ∈ Admissible θ π ε) : Tests θ π ε (μ : Measure (E × E)) := by
  haveI : Nonempty E := nonempty_of_isProbabilityMeasure (θ : Measure E)
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have hdis : (μ : Measure (E × E)) =
      (μ : Measure (E × E)).fst ⊗ₘ (μ : Measure (E × E)).condKernel :=
    (Measure.disintegrate (μ : Measure (E × E)) (μ : Measure (E × E)).condKernel).symm
  let μ₁ : ProbabilityMeasure E := ⟨(μ : Measure (E × E)).fst, inferInstance⟩
  obtain ⟨hW, hae⟩ := hμ μ₁ (μ : Measure (E × E)).condKernel inferInstance hdis
  refine ⟨fun f hf => ?_, fun f hf g => ?_⟩
  · have := hW f hf
    rw [hdis, int_fst_compProd _ _ f hf.continuous.measurable (|f x₀| + C) (lip_bound hC hf x₀)]
    exact this
  · have hΦm : Measurable fun x => ∫ y, f y ∂(π x) :=
      (StronglyMeasurable.integral_kernel (κ := π) hf.continuous.stronglyMeasurable).measurable
    rw [hdis, int_compProd_test _ _ (fun x => (g x : ℝ)) f (fun x => ∫ y, f y ∂(π x) + ε)
      (NNReal.continuous_coe.comp g.continuous).measurable hf.continuous.measurable
      (hΦm.add_const ε) (nndist g 0 : ℝ) (|f x₀| + C) (|f x₀| + C + |ε|) (gnorm g) (lip_bound hC hf x₀) ?_]
    · apply integral_nonpos_of_ae
      filter_upwards [hae] with x hx
      have h1 := hx f hf
      have h2 : (0 : ℝ) ≤ (g x : ℝ) := (g x).2
      have h3 : ∫ y, f y ∂((μ : Measure (E × E)).condKernel x) - (∫ y, f y ∂(π x) + ε) ≤ 0 := by
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos h2 h3
    · intro x
      have h4 := int_abs_le (π x) f (|f x₀| + C) (lip_bound hC hf x₀)
      have h5 := abs_add_le (∫ y, f y ∂(π x)) ε
      linarith

lemma adm_sup [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {C : ℝ}
    (hC : ∀ x y : E, dist x y ≤ C) (ε : ℝ) (θ : ProbabilityMeasure E)
    (π : Kernel E E) [IsMarkovKernel π] (μ : ProbabilityMeasure (E × E))
    (hμ : Tests θ π ε (μ : Measure (E × E))) : μ ∈ Admissible θ π ε := by
  classical
  haveI : Nonempty E := nonempty_of_isProbabilityMeasure (θ : Measure E)
  let x₀ : E := Classical.choice inferInstance
  intro μ₁ K hK hρ
  haveI := hK
  constructor
  · intro f hf
    have h := hμ.1 f hf
    rw [hρ, int_fst_compProd (μ₁ : Measure E) K f hf.continuous.measurable
      (|f x₀| + C) (lip_bound hC hf x₀)] at h
    exact h
  · obtain ⟨F, hFl, hFc⟩ := countable_lip hC
    have hbound (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
        |∫ y, F n y ∂ν| ≤ |F n x₀| + C := by
      have hb : ∀ᵐ y ∂ν, ‖F n y‖ ≤ |F n x₀| + C :=
        Filter.Eventually.of_forall fun y => by
          simpa only [Real.norm_eq_abs] using lip_bound hC (hFl n) x₀ y
      simpa using norm_integral_le_of_norm_le_const hb
    have hm (L : Kernel E E) (n : ℕ) :
        Measurable (fun x => ∫ y, F n y ∂(L x)) :=
      ((hFl n).continuous.stronglyMeasurable.integral_kernel (κ := L)).measurable
    have hn (n : ℕ) : ∀ᵐ x ∂(μ₁ : Measure E),
        (∫ y, F n y ∂(K x)) - ((∫ y, F n y ∂(π x)) + ε) ≤ 0 := by
      have hc : Measurable (fun x => (∫ y, F n y ∂(π x)) + ε) :=
        (hm π n).add_const ε
      have hD (x : E) : |(∫ y, F n y ∂(π x)) + ε| ≤ |F n x₀| + C + |ε| :=
        (abs_add_le _ _).trans (add_le_add (hbound (π x) n) le_rfl)
      apply ae_nonpos_of_test (μ₁ : Measure E) _ ((hm K n).sub hc)
      · apply Integrable.of_bound (((hm K n).sub hc).aestronglyMeasurable)
          ((|F n x₀| + C) + (|F n x₀| + C + |ε|))
        filter_upwards with x
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (hbound (K x) n) (hD x))
      · intro g
        have hg : Measurable (fun x => (g x : ℝ)) := by fun_prop
        have hgB (x : E) : |(g x : ℝ)| ≤ (nndist g 0 : ℝ) := by
          simpa only [abs_of_nonneg (g x).coe_nonneg] using
            (NNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound g x))
        have ht := hμ.2 (F n) (hFl n) g
        rw [hρ, int_compProd_test (μ₁ : Measure E) K
          (fun x => (g x : ℝ)) (F n) (fun x => (∫ y, F n y ∂(π x)) + ε)
          hg (hFl n).continuous.measurable hc (nndist g 0 : ℝ) (|F n x₀| + C)
          (|F n x₀| + C + |ε|) hgB (lip_bound hC (hFl n) x₀) hD] at ht
        exact ht
    have hall := ae_all_iff.2 hn
    filter_upwards [hall] with x hx
    intro f hf
    apply hFc f hf (K x) (π x) inferInstance inferInstance ε
    intro n
    have h := hx n
    linarith

lemma adm_iff [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {C : ℝ}
    (hC : ∀ x y : E, dist x y ≤ C) (ε : ℝ) (θ : ProbabilityMeasure E)
    (π : Kernel E E) [IsMarkovKernel π] (μ : ProbabilityMeasure (E × E)) :
    μ ∈ Admissible θ π ε ↔ Tests θ π ε (μ : Measure (E × E)) :=
  ⟨adm_sub hC ε θ π μ, adm_sup hC ε θ π μ⟩

lemma tests_closed [TopologicalSpace.SeparableSpace E] {C : ℝ}
    (hC : ∀ x y : E, dist x y ≤ C) (ε : ℝ) (θ : ProbabilityMeasure E)
    (π : Kernel E E) [IsMarkovKernel π] (hπ : Continuous (kernelProbability π)) :
    IsClosed {μ : ProbabilityMeasure (E × E) | Tests θ π ε (μ : Measure (E × E))} := by
  haveI : Nonempty E := nonempty_of_isProbabilityMeasure (θ : Measure E)
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have h1 : IsClosed {μ : ProbabilityMeasure (E × E) | ∀ f : E → ℝ, LipschitzWith 1 f →
      ∫ p, f p.1 ∂(μ : Measure (E × E)) - ∫ x, f x ∂(θ : Measure E) ≤ ε} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_le ?_ continuous_const
    refine Continuous.sub ?_ continuous_const
    exact cont_int (fun p => f p.1) (hf.continuous.comp continuous_fst) (|f x₀| + C)
      (fun p => lip_bound hC hf x₀ p.1)
  have h2 : IsClosed {μ : ProbabilityMeasure (E × E) | ∀ f : E → ℝ, LipschitzWith 1 f →
      ∀ g : E →ᵇ ℝ≥0, ∫ p, (g p.1 : ℝ) * (f p.2 - (∫ y, f y ∂(π p.1) + ε))
        ∂(μ : Measure (E × E)) ≤ 0} := by
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_iInter fun g =>
      isClosed_le ?_ continuous_const
    have hΦ := feller_cont π hπ f hf.continuous (|f x₀| + C) (lip_bound hC hf x₀)
    refine cont_int _ ?_ ((nndist g 0 : ℝ) * ((|f x₀| + C) + ((|f x₀| + C) + |ε|))) ?_
    · exact ((NNReal.continuous_coe.comp g.continuous).comp continuous_fst).mul
        ((hf.continuous.comp continuous_snd).sub ((hΦ.comp continuous_fst).add continuous_const))
    · intro p
      exact bnd_mul (gnorm g p.1) (bnd3 (lip_bound hC hf x₀ p.2)
        (int_abs_le (π p.1) f (|f x₀| + C) (lip_bound hC hf x₀)))
  exact h1.inter h2

theorem closed_main [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {C : ℝ}
    (hC : ∀ x y : E, dist x y ≤ C) (ε : ℝ) (θ : ProbabilityMeasure E)
    (π : Kernel E E) [IsMarkovKernel π] (hπ : Continuous (kernelProbability π)) :
    IsClosed (Admissible θ π ε) := by
  have h : Admissible θ π ε = {μ : ProbabilityMeasure (E × E) | Tests θ π ε (μ : Measure (E × E))} := by
    ext μ
    exact adm_iff hC ε θ π μ
  rw [h]
  exact tests_closed hC ε θ π hπ

end OMA.S_mo_265841.Pf

theorem OMA.solution : type_of% @OMA.S_mo_265841.main := by
  intro E _ _ _ _ _ hC ε _ θ π _ hπ
  obtain ⟨C, hC⟩ := hC
  exact OMA.S_mo_265841.Pf.closed_main hC ε θ π hπ
