import OMAStatements.S_mo_479673

-- Problem: Sharpness of Doob's upcrossing inequality
-- Upstream: formal-conjectures statements/mo-479673.lean:0 (declaration OMA.S_mo_479673.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory

namespace Doob479673

/-! Shared definitions -/

/-- Uniform probability measure on the four-point space `Fin 4`. -/
noncomputable def μ4 : Measure (Fin 4) := (PMF.uniformOfFintype (Fin 4)).toMeasure

instance μ4_prob : IsProbabilityMeasure μ4 := by
  unfold μ4
  infer_instance

/-- The middle sigma-algebra, with atoms `{0,1}` and `{2,3}`. -/
def F1 : MeasurableSpace (Fin 4) where
  MeasurableSet' s := (((0 : Fin 4) ∈ s ↔ (1 : Fin 4) ∈ s) ∧ ((2 : Fin 4) ∈ s ↔ (3 : Fin 4) ∈ s))
  measurableSet_empty := by simp
  measurableSet_compl s hs := by
    simp only [Set.mem_compl_iff]
    exact ⟨not_congr hs.1, not_congr hs.2⟩
  measurableSet_iUnion f hf := by
    simp only [Set.mem_iUnion]
    exact ⟨⟨fun ⟨i, hi⟩ => ⟨i, (hf i).1.1 hi⟩, fun ⟨i, hi⟩ => ⟨i, (hf i).1.2 hi⟩⟩,
      ⟨fun ⟨i, hi⟩ => ⟨i, (hf i).2.1 hi⟩, fun ⟨i, hi⟩ => ⟨i, (hf i).2.2 hi⟩⟩⟩

lemma measurableSet_F1_iff (s : Set (Fin 4)) :
    MeasurableSet[F1] s ↔
      (((0 : Fin 4) ∈ s ↔ (1 : Fin 4) ∈ s) ∧ ((2 : Fin 4) ∈ s ↔ (3 : Fin 4) ∈ s)) :=
  Iff.rfl

/-- The sequence of sigma-algebras: trivial, then `F1`, then everything. -/
def seqF : ℕ → MeasurableSpace (Fin 4)
  | 0 => ⊥
  | 1 => F1
  | _ + 2 => ⊤

lemma seqF_mono : Monotone seqF := by
  apply monotone_nat_of_le_succ
  intro n
  match n with
  | 0 => exact bot_le
  | 1 => exact le_top
  | _ + 2 => exact le_rfl

/-- The filtration. -/
def filt : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) where
  seq := seqF
  mono' := seqF_mono
  le' _ := le_top

lemma filt_zero : filt 0 = ⊥ := rfl
lemma filt_one : filt 1 = F1 := rfl
lemma filt_add_two (n : ℕ) : filt (n + 2) = ⊤ := rfl

/-- The martingale: `X 0 = (a+b)/2`, `X 1 = (a,a,b,b)`, `X n = (b, 2a-b, b, b)` for `n ≥ 2`. -/
noncomputable def X (a b : ℝ) : ℕ → Fin 4 → ℝ
  | 0 => fun _ => (a + b) / 2
  | 1 => ![a, a, b, b]
  | _ + 2 => ![b, 2 * a - b, b, b]

lemma X_zero (a b : ℝ) (ω : Fin 4) : X a b 0 ω = (a + b) / 2 := rfl
lemma X_one (a b : ℝ) : X a b 1 = ![a, a, b, b] := rfl
lemma X_add_two (a b : ℝ) (n : ℕ) : X a b (n + 2) = ![b, 2 * a - b, b, b] := rfl

/-! Integrals over the four-point space -/

namespace A

lemma real_singleton (x : Fin 4) : μ4.real {x} = 1 / 4 := by
  rw [measureReal_def, μ4, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [ENNReal.toReal_inv]
  norm_num

end A

lemma integral_μ4 (f : Fin 4 → ℝ) : ∫ ω, f ω ∂μ4 = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [integral_fintype (Integrable.of_finite), Fin.sum_univ_four]
  simp only [A.real_singleton, smul_eq_mul]
  ring

lemma setIntegral_μ4 (f : Fin 4 → ℝ) (s : Set (Fin 4)) :
    ∫ ω in s, f ω ∂μ4 =
      (s.indicator f 0 + s.indicator f 1 + s.indicator f 2 + s.indicator f 3) / 4 := by
  rw [← integral_indicator (MeasurableSet.of_discrete), integral_μ4]

/-! The martingale property -/

namespace B

lemma meas_one (a b : ℝ) : Measurable[F1] (X a b 1) := by
  intro t _
  rw [measurableSet_F1_iff]
  have h0 : X a b 1 0 = a := rfl
  have h1 : X a b 1 1 = a := rfl
  have h2 : X a b 1 2 = b := rfl
  have h3 : X a b 1 3 = b := rfl
  simp only [Set.mem_preimage, h0, h1, h2, h3]
  exact ⟨trivial, trivial⟩

lemma adapted (a b : ℝ) : StronglyAdapted filt (X a b) := by
  intro i
  match i with
  | 0 =>
    rw [filt_zero]
    exact stronglyMeasurable_const
  | 1 =>
    rw [filt_one]
    exact (meas_one a b).stronglyMeasurable
  | n + 2 =>
    rw [filt_add_two]
    exact measurable_from_top.stronglyMeasurable

lemma step0 (a b : ℝ) (s : Set (Fin 4)) (hs : MeasurableSet[filt 0] s) :
    ∫ ω in s, X a b 0 ω ∂μ4 = ∫ ω in s, X a b 1 ω ∂μ4 := by
  rw [filt_zero, MeasurableSpace.measurableSet_bot_iff] at hs
  rw [setIntegral_μ4, setIntegral_μ4]
  have v0 : X a b 1 0 = a := rfl
  have v1 : X a b 1 1 = a := rfl
  have v2 : X a b 1 2 = b := rfl
  have v3 : X a b 1 3 = b := rfl
  rcases hs with h | h
  · subst h
    simp only [Set.indicator_empty]
  · subst h
    simp only [Set.indicator_univ, X_zero, v0, v1, v2, v3]
    ring

lemma step1 (a b : ℝ) (s : Set (Fin 4)) (hs : MeasurableSet[filt 1] s) :
    ∫ ω in s, X a b 1 ω ∂μ4 = ∫ ω in s, X a b 2 ω ∂μ4 := by
  rw [filt_one, measurableSet_F1_iff] at hs
  obtain ⟨h01, h23⟩ := hs
  rw [setIntegral_μ4, setIntegral_μ4]
  have u0 : X a b 1 0 = a := rfl
  have u1 : X a b 1 1 = a := rfl
  have u2 : X a b 1 2 = b := rfl
  have u3 : X a b 1 3 = b := rfl
  have w0 : X a b 2 0 = b := rfl
  have w1 : X a b 2 1 = 2 * a - b := rfl
  have w2 : X a b 2 2 = b := rfl
  have w3 : X a b 2 3 = b := rfl
  by_cases h0 : (0 : Fin 4) ∈ s
  · have h1 : (1 : Fin 4) ∈ s := h01.mp h0
    by_cases h2 : (2 : Fin 4) ∈ s
    · have h3 : (3 : Fin 4) ∈ s := h23.mp h2
      simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        Set.indicator_of_mem h3, u0, u1, u2, u3, w0, w1, w2, w3]
      ring
    · have h3 : (3 : Fin 4) ∉ s := fun h => h2 (h23.mpr h)
      simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem h3, u0, u1, w0, w1]
      ring
  · have h1 : (1 : Fin 4) ∉ s := fun h => h0 (h01.mpr h)
    by_cases h2 : (2 : Fin 4) ∈ s
    · have h3 : (3 : Fin 4) ∈ s := h23.mp h2
      simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
        Set.indicator_of_mem h3, u2, u3, w2, w3]
    · have h3 : (3 : Fin 4) ∉ s := fun h => h2 (h23.mpr h)
      simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]

end B

lemma martingale_X (a b : ℝ) : Martingale (X a b) filt μ4 := by
  refine martingale_of_setIntegral_eq_succ (B.adapted a b) (fun i => Integrable.of_finite) ?_
  intro i s hs
  match i with
  | 0 => exact B.step0 a b s hs
  | 1 => exact B.step1 a b s hs
  | n + 2 => rfl

/-! Upcrossing counts on each sample point (N = 3) -/

namespace C

lemma hit_eq {u : ℕ → Fin 4 → ℝ} {s : Set ℝ} {n m k : ℕ} {ω : Fin 4} (hnk : n ≤ k)
    (hkm : k ≤ m) (hk : u k ω ∈ s) (hbefore : ∀ j, n ≤ j → j < k → u j ω ∉ s) :
    hittingBtwn u s n m ω = k := by
  refine le_antisymm (hittingBtwn_le_of_mem hnk hkm hk) (not_lt.1 fun h => ?_)
  obtain ⟨j, hj, hjs⟩ := (hittingBtwn_lt_iff k hkm).1 h
  exact hbefore j hj.1 hj.2 hjs

lemma hit_none {u : ℕ → Fin 4 → ℝ} {s : Set ℝ} {n m : ℕ} {ω : Fin 4}
    (h : ∀ j, n ≤ j → j ≤ m → u j ω ∉ s) : hittingBtwn u s n m ω = m :=
  hittingBtwn_eq_end_iff.2 fun ⟨j, hj, hjs⟩ => absurd hjs (h j hj.1 hj.2)

lemma uct_one (a b : ℝ) (f : ℕ → Fin 4 → ℝ) (N : ℕ) (ω : Fin 4) :
    upperCrossingTime a b f N 1 ω =
      hittingBtwn f (Set.Ici b) (hittingBtwn f (Set.Iic a) 0 N ω) N ω :=
  upperCrossingTime_succ

lemma uct_succ (a b : ℝ) (f : ℕ → Fin 4 → ℝ) (N n : ℕ) (ω : Fin 4) :
    upperCrossingTime a b f N (n + 1) ω =
      hittingBtwn f (Set.Ici b)
        (hittingBtwn f (Set.Iic a) (upperCrossingTime a b f N n ω) N ω) N ω :=
  upperCrossingTime_succ

/-- If the first upcrossing already ends at `N = 3`, there are no upcrossings. -/
lemma upc_eq_zero (a b : ℝ) (hab : a < b) (ω : Fin 4)
    (h1 : upperCrossingTime a b (X a b) 3 1 ω = 3) :
    upcrossingsBefore a b (X a b) 3 ω = 0 := by
  refine Nat.eq_zero_of_le_zero (not_lt.1 fun h => ?_)
  have hlt := upperCrossingTime_lt_of_le_upcrossingsBefore (n := 1) (by norm_num : (0 : ℕ) < 3)
    hab (show 1 ≤ upcrossingsBefore a b (X a b) 3 ω from h)
  rw [h1] at hlt
  exact lt_irrefl _ hlt

end C

lemma upc_zero (a b : ℝ) (hab : a < b) : upcrossingsBefore a b (X a b) 3 0 = 1 := by
  have x00 : X a b 0 0 = (a + b) / 2 := rfl
  have x10 : X a b 1 0 = a := rfl
  have x20 : X a b 2 0 = b := rfl
  have x30 : X a b 3 0 = b := rfl
  have l0 : hittingBtwn (X a b) (Set.Iic a) 0 3 0 = 1 := by
    refine C.hit_eq (by norm_num) (by norm_num) ?_ ?_
    · rw [x10]
      exact Set.mem_Iic.2 le_rfl
    · intro j hj0 hj1
      interval_cases j
      rw [x00, Set.mem_Iic, not_le]
      linarith
  have u0 : hittingBtwn (X a b) (Set.Ici b) 1 3 0 = 2 := by
    refine C.hit_eq (by norm_num) (by norm_num) ?_ ?_
    · rw [x20]
      exact Set.mem_Ici.2 le_rfl
    · intro j hj0 hj1
      interval_cases j
      rw [x10, Set.mem_Ici, not_le]
      exact hab
  have uct1 : upperCrossingTime a b (X a b) 3 1 0 = 2 := by
    rw [C.uct_one, l0, u0]
  have l1 : hittingBtwn (X a b) (Set.Iic a) 2 3 0 = 3 := by
    refine C.hit_none ?_
    intro j hj0 hj1
    interval_cases j
    · rw [x20, Set.mem_Iic, not_le]
      exact hab
    · rw [x30, Set.mem_Iic, not_le]
      exact hab
  have uct2 : upperCrossingTime a b (X a b) 3 2 0 = 3 := by
    refine (C.uct_succ a b (X a b) 3 1 0).trans ?_
    rw [uct1, l1]
    exact hittingBtwn_of_le le_rfl
  have hbdd := upperCrossingTime_lt_bddAbove (a := a) (b := b) (f := X a b) (N := 3)
    (ω := (0 : Fin 4)) hab
  refine le_antisymm (not_lt.1 fun h => ?_) ?_
  · have hlt := upperCrossingTime_lt_of_le_upcrossingsBefore (n := 2)
      (by norm_num : (0 : ℕ) < 3) hab (show 2 ≤ upcrossingsBefore a b (X a b) 3 0 from h)
    rw [uct2] at hlt
    exact lt_irrefl _ hlt
  · refine le_csSup hbdd ?_
    show upperCrossingTime a b (X a b) 3 1 0 < 3
    rw [uct1]
    norm_num

lemma upc_one (a b : ℝ) (hab : a < b) : upcrossingsBefore a b (X a b) 3 1 = 0 := by
  have x00 : X a b 0 1 = (a + b) / 2 := rfl
  have x11 : X a b 1 1 = a := rfl
  have x21 : X a b 2 1 = 2 * a - b := rfl
  have x31 : X a b 3 1 = 2 * a - b := rfl
  have l0 : hittingBtwn (X a b) (Set.Iic a) 0 3 1 = 1 := by
    refine C.hit_eq (by norm_num) (by norm_num) ?_ ?_
    · rw [x11]
      exact Set.mem_Iic.2 le_rfl
    · intro j hj0 hj1
      interval_cases j
      rw [x00, Set.mem_Iic, not_le]
      linarith
  have u0 : hittingBtwn (X a b) (Set.Ici b) 1 3 1 = 3 := by
    refine C.hit_none ?_
    intro j hj0 hj1
    interval_cases j
    · rw [x11, Set.mem_Ici, not_le]
      exact hab
    · rw [x21, Set.mem_Ici, not_le]
      linarith
    · rw [x31, Set.mem_Ici, not_le]
      linarith
  refine C.upc_eq_zero a b hab 1 ?_
  rw [C.uct_one, l0, u0]

lemma upc_two (a b : ℝ) (hab : a < b) : upcrossingsBefore a b (X a b) 3 2 = 0 := by
  have x0 : X a b 0 2 = (a + b) / 2 := rfl
  have x1 : X a b 1 2 = b := rfl
  have x2 : X a b 2 2 = b := rfl
  have x3 : X a b 3 2 = b := rfl
  have l0 : hittingBtwn (X a b) (Set.Iic a) 0 3 2 = 3 := by
    refine C.hit_none ?_
    intro j hj0 hj1
    interval_cases j
    · rw [x0, Set.mem_Iic, not_le]
      linarith
    · rw [x1, Set.mem_Iic, not_le]
      exact hab
    · rw [x2, Set.mem_Iic, not_le]
      exact hab
    · rw [x3, Set.mem_Iic, not_le]
      exact hab
  refine C.upc_eq_zero a b hab 2 ?_
  rw [C.uct_one, l0]
  exact hittingBtwn_of_le le_rfl

lemma upc_three (a b : ℝ) (hab : a < b) : upcrossingsBefore a b (X a b) 3 3 = 0 := by
  have x0 : X a b 0 3 = (a + b) / 2 := rfl
  have x1 : X a b 1 3 = b := rfl
  have x2 : X a b 2 3 = b := rfl
  have x3 : X a b 3 3 = b := rfl
  have l0 : hittingBtwn (X a b) (Set.Iic a) 0 3 3 = 3 := by
    refine C.hit_none ?_
    intro j hj0 hj1
    interval_cases j
    · rw [x0, Set.mem_Iic, not_le]
      linarith
    · rw [x1, Set.mem_Iic, not_le]
      exact hab
    · rw [x2, Set.mem_Iic, not_le]
      exact hab
    · rw [x3, Set.mem_Iic, not_le]
      exact hab
  refine C.upc_eq_zero a b hab 3 ?_
  rw [C.uct_one, l0]
  exact hittingBtwn_of_le le_rfl

end Doob479673

/-! Final assembly -/

open Doob479673

theorem OMA.solution : type_of% @OMA.S_mo_479673.main := by
  intro a b hab
  refine ⟨Fin 4, inferInstance, μ4, inferInstance, filt, X a b, 3, martingale_X a b, ?_, ?_, ?_⟩
  · intro ω
    rw [X_zero]
    constructor <;> linarith
  · rw [integral_μ4, upc_zero a b hab, upc_one a b hab, upc_two a b hab, upc_three a b hab]
    norm_num
  · rw [integral_μ4, integral_μ4, upc_zero a b hab, upc_one a b hab, upc_two a b hab,
      upc_three a b hab]
    have v0 : X a b 3 0 = b := rfl
    have v1 : X a b 3 1 = 2 * a - b := rfl
    have v2 : X a b 3 2 = b := rfl
    have v3 : X a b 3 3 = b := rfl
    have e1 : max (a - b) 0 = 0 := max_eq_right (by linarith)
    have e2 : max (a - (2 * a - b)) 0 = b - a := by
      rw [max_eq_left (by linarith)]
      ring
    rw [v0, v1, v2, v3, e1, e2]
    ring
