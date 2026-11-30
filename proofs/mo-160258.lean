import OMAStatements.S_mo_160258

-- Problem: Link between presence of attracting random fixed points and synchronisation - is this an open question?
-- Upstream: formal-conjectures statements/mo-160258.lean:0 (declaration OMA.S_mo_160258.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal

namespace MO160258

abbrev I := Bool × Bool

noncomputable def ν : Measure I := (4 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure ν := by
  constructor
  simp [ν, Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

noncomputable def P : Measure (ℕ → I) := Measure.infinitePi (fun _ : ℕ => ν)

def step (i : I) : ℤ := if i.1 then 1 else -1

def G (u : ℕ → I) (n : ℕ) : ℤ := ∑ s ∈ Finset.range n, step (u s)

def F (i : I) (x : ℕ → Bool) : ℕ → Bool :=
  if i.1 then (fun n => if n = 0 then i.2 else x (n - 1)) else (fun n => x (n + 1))

def A (j : ℕ) : Set (ℕ → I) :=
  {u | ∃ t, u t = (true, true) ∧ G u t = j ∧ ∀ s ≤ t, G u s ≤ j}

open Classical in
noncomputable def a (u : ℕ → I) : ℕ → Bool := fun j => if u ∈ A j then true else false

noncomputable def ms : MetricSpace (ℕ → Bool) :=
  PiNat.metricSpaceOfDiscreteUniformity (E := fun _ => Bool) (fun _ => rfl)

lemma dist_eq_one (x y : ℕ → Bool) (h : x 0 ≠ y 0) : @dist _ ms.toDist x y = 1 := by
  have hne : x ≠ y := fun h' => h (by rw [h'])
  rw [show @dist _ ms.toDist x y = (1/2 : ℝ) ^ PiNat.firstDiff x y from PiNat.dist_eq_of_ne hne]
  have : PiNat.firstDiff x y = 0 := by
    by_contra hc
    exact h (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hc))
  simp [this]

lemma compact_ms : @CompactSpace (ℕ → Bool) ms.toUniformSpace.toTopologicalSpace :=
  (inferInstance : CompactSpace (ℕ → Bool))

lemma borel_ms : @BorelSpace (ℕ → Bool) ms.toUniformSpace.toTopologicalSpace MeasurableSpace.pi :=
  (inferInstance : BorelSpace (ℕ → Bool))

lemma continuous_F (i : I) :
    @Continuous _ _ ms.toUniformSpace.toTopologicalSpace ms.toUniformSpace.toTopologicalSpace (F i) := by
  show Continuous (F i)
  unfold F
  split_ifs
  · refine continuous_pi fun n => ?_
    split_ifs
    · exact continuous_const
    · exact continuous_apply _
  · exact continuous_pi fun n => continuous_apply _

lemma measurable_F_i (i : I) : Measurable (F i) := by
  unfold F
  split_ifs
  · refine measurable_pi_iff.mpr fun n => ?_
    split_ifs
    · exact measurable_const
    · exact measurable_pi_apply _
  · exact measurable_pi_iff.mpr fun n => measurable_pi_apply _

lemma measurable_F : Measurable (fun p : I × (ℕ → Bool) => F p.1 p.2) :=
  measurable_from_prod_countable_right fun i => measurable_F_i i

lemma G_zero' (u : ℕ → I) : G u 0 = 0 := by simp [G]

lemma G_succ' (u : ℕ → I) (t : ℕ) : G u (t + 1) = step (u 0) + G (fun n => u (n + 1)) t := by
  unfold G
  rw [Finset.sum_range_succ', add_comm]

lemma measurable_G (t : ℕ) : Measurable (fun u : ℕ → I => G u t) := by
  have h1 : Measurable (fun u : ℕ → I => fun s : Fin t => u s) :=
    measurable_pi_lambda _ (fun s => measurable_pi_apply _)
  have h2 : Measurable (fun v : Fin t → I => ∑ s : Fin t, step (v s)) := measurable_of_countable _
  have : (fun u : ℕ → I => G u t) =
      (fun v : Fin t → I => ∑ s : Fin t, step (v s)) ∘ (fun u : ℕ → I => fun s : Fin t => u s) := by
    funext u
    simp [G, Finset.sum_range]
  rw [this]
  exact h2.comp h1

lemma measurableSet_A (j : ℕ) : MeasurableSet (A j) := by
  have : A j = ⋃ t, ({u : ℕ → I | u t = (true, true)} ∩ {u | G u t = j} ∩
      ⋂ s, {u | s ≤ t → G u s ≤ j}) := by
    ext u
    simp [A, and_assoc]
  rw [this]
  refine MeasurableSet.iUnion fun t =>
    MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.iInter fun s => ?_)
  · exact measurable_pi_apply t (measurableSet_singleton _)
  · exact measurable_G t (measurableSet_singleton _)
  · by_cases hs : s ≤ t
    · simp only [hs, true_implies]
      exact (measurable_G s) (MeasurableSet.of_discrete : MeasurableSet {z : ℤ | z ≤ (j : ℤ)})
    · simp [hs]

lemma mem_A_push (u : ℕ → I) (h : (u 0).1 = true) (k : ℕ) :
    u ∈ A (k + 1) ↔ (fun n => u (n + 1)) ∈ A k := by
  have hs : step (u 0) = 1 := by simp [step, h]
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    cases t with
    | zero =>
      rw [G_zero'] at h2
      omega
    | succ t =>
      refine ⟨t, h1, ?_, fun s hs' => ?_⟩
      · rw [G_succ', hs] at h2
        push_cast at h2
        omega
      · have := h3 (s + 1) (by omega)
        rw [G_succ', hs] at this
        push_cast at this
        omega
  · rintro ⟨t, h1, h2, h3⟩
    refine ⟨t + 1, h1, ?_, fun s hs' => ?_⟩
    · rw [G_succ', hs, h2]
      push_cast
      ring
    · cases s with
      | zero =>
        rw [G_zero']
        omega
      | succ s =>
        have := h3 s (by omega)
        rw [G_succ', hs]
        push_cast
        omega

lemma mem_A0_push (u : ℕ → I) (h : (u 0).1 = true) : u ∈ A 0 ↔ (u 0).2 = true := by
  have hs : step (u 0) = 1 := by simp [step, h]
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    cases t with
    | zero => rw [h1]
    | succ t =>
      have := h3 (0 + 1) (by omega)
      rw [G_succ', hs, G_zero'] at this
      omega
  · intro h2
    refine ⟨0, Prod.ext_iff.mpr ⟨h, h2⟩, by simp [G_zero'], fun s hs' => ?_⟩
    have : s = 0 := by omega
    subst this
    simp [G_zero']

lemma mem_A_pop (u : ℕ → I) (h : (u 0).1 = false) (k : ℕ) :
    u ∈ A k ↔ (fun n => u (n + 1)) ∈ A (k + 1) := by
  have hs : step (u 0) = -1 := by simp [step, h]
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    cases t with
    | zero =>
      rw [h1] at h
      simp at h
    | succ t =>
      refine ⟨t, h1, ?_, fun s hs' => ?_⟩
      · rw [G_succ', hs] at h2
        push_cast
        omega
      · have := h3 (s + 1) (by omega)
        rw [G_succ', hs] at this
        push_cast
        omega
  · rintro ⟨t, h1, h2, h3⟩
    refine ⟨t + 1, h1, ?_, fun s hs' => ?_⟩
    · rw [G_succ', hs, h2]
      push_cast
      ring
    · cases s with
      | zero =>
        rw [G_zero']
        omega
      | succ s =>
        have := h3 s (by omega)
        rw [G_succ', hs]
        push_cast at this ⊢
        omega

lemma a_eq_true (u : ℕ → I) (j : ℕ) : a u j = true ↔ u ∈ A j := by
  unfold a
  split_ifs with h
  · simp [h]
  · simp [h]

lemma measurable_a : Measurable a := by
  refine measurable_pi_iff.mpr fun j => measurable_to_countable' fun b => ?_
  cases b with
  | true =>
    have : (fun u => a u j) ⁻¹' {true} = A j := by
      ext u
      simp [a_eq_true]
    rw [this]
    exact measurableSet_A j
  | false =>
    have : (fun u => a u j) ⁻¹' {false} = (A j)ᶜ := by
      ext u
      simp [← a_eq_true]
    rw [this]
    exact (measurableSet_A j).compl

lemma a_inv (u : ℕ → I) : F (u 0) (a (fun n => u (n + 1))) = a u := by
  funext n
  rw [Bool.eq_iff_iff, a_eq_true]
  by_cases h : (u 0).1 = true
  · cases n with
    | zero =>
      simp only [F, h, if_true]
      simpa using (mem_A0_push u h).symm
    | succ n =>
      simp only [F, h, if_true]
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      rw [a_eq_true]
      exact (mem_A_push u h n).symm
  · have h' : (u 0).1 = false := by simpa using h
    simp only [F, h']
    simp only [Bool.false_eq_true, if_false]
    rw [a_eq_true]
    exact (mem_A_pop u h' n).symm

namespace W1

instance isProb_P : IsProbabilityMeasure P := by
  unfold P; infer_instance

noncomputable def filt : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → I)) where
  seq n := ⨆ j ∈ Set.Iic n, MeasurableSpace.comap (fun u : ℕ → I => u j) inferInstance
  mono' _ _ hij := biSup_mono fun _ hk => le_trans hk hij
  le' _ := iSup₂_le fun j _ => (measurable_pi_apply j).comap_le

lemma step_abs (i : I) : |((step i : ℤ) : ℝ)| = 1 := by
  unfold step; split_ifs <;> simp

noncomputable def M (n : ℕ) (u : ℕ → I) : ℝ := (G u (n + 1) : ℝ)

lemma M_succ_sub (n : ℕ) (u : ℕ → I) :
    M (n + 1) u - M n u = ((step (u (n + 1)) : ℤ) : ℝ) := by
  unfold M G
  rw [Finset.sum_range_succ _ (n + 1)]
  push_cast
  ring

lemma M_eq (n : ℕ) : M n = fun u => ∑ s ∈ Finset.range (n + 1), ((step (u s) : ℤ) : ℝ) := by
  funext u
  unfold M G
  push_cast
  rfl

lemma meas_step_comp (j : ℕ) :
    Measurable[MeasurableSpace.comap (fun u : ℕ → I => u j) inferInstance]
      (fun u : ℕ → I => ((step (u j) : ℤ) : ℝ)) :=
  (measurable_of_finite (fun i : I => ((step i : ℤ) : ℝ))).comp (comap_measurable _)

lemma M_meas (n : ℕ) : Measurable[filt n] (M n) := by
  rw [M_eq]
  refine Finset.measurable_sum _ fun s hs => ?_
  have hs' : s ∈ Set.Iic n := by
    simp only [Finset.mem_range] at hs
    simp only [Set.mem_Iic]
    omega
  have hle : MeasurableSpace.comap (fun u : ℕ → I => u s) inferInstance ≤ filt n :=
    le_iSup₂ (f := fun j (_ : j ∈ Set.Iic n) =>
      MeasurableSpace.comap (fun u : ℕ → I => u j) inferInstance) s hs'
  exact (meas_step_comp s).mono hle le_rfl

lemma term_int (s : ℕ) : Integrable (fun u : ℕ → I => ((step (u s) : ℤ) : ℝ)) P := by
  refine Integrable.of_bound
    ((measurable_of_finite (fun i : I => ((step i : ℤ) : ℝ))).comp
      (measurable_pi_apply s)).aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs]
  exact (step_abs _).le

lemma M_int (n : ℕ) : Integrable (M n) P := by
  rw [M_eq]
  exact integrable_finsetSum _ fun s _ => term_int s

lemma integral_step (n : ℕ) : ∫ u, ((step (u n) : ℤ) : ℝ) ∂P = 0 := by
  have hm : P.map (fun u : ℕ → I => u n) = ν := by
    unfold P
    exact Measure.infinitePi_map_eval _ n
  have h := integral_map (μ := P) (φ := fun u : ℕ → I => u n)
    (f := fun i : I => ((step i : ℤ) : ℝ)) (measurable_pi_apply n).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable
  rw [hm] at h
  rw [← h]
  simp [ν, integral_smul_measure, Fintype.sum_prod_type, step]

lemma indep_succ (n : ℕ) :
    Indep (MeasurableSpace.comap (fun u : ℕ → I => u (n + 1)) inferInstance) (filt n) P := by
  have hi : iIndep (fun j => MeasurableSpace.comap (fun u : ℕ → I => u j) inferInstance) P := by
    have h := iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ (x : I) => x)
      (fun _ => measurable_id)
    exact (iIndepFun_iff_iIndep _ _ _).1 h
  have h := indep_iSup_of_disjoint (fun j => (measurable_pi_apply j).comap_le) hi
    (S := {n + 1}) (T := Set.Iic n) (Set.disjoint_singleton_left.2 (by simp))
  rw [iSup_singleton] at h
  exact h

lemma condexp_zero (n : ℕ) : P[M (n + 1) - M n | filt n] =ᵐ[P] 0 := by
  have hfun : M (n + 1) - M n = fun u => ((step (u (n + 1)) : ℤ) : ℝ) := by
    funext u
    simp only [Pi.sub_apply]
    exact M_succ_sub n u
  rw [hfun]
  refine (condExp_indep_eq ((measurable_pi_apply (n + 1)).comap_le) (filt.le n)
    (meas_step_comp (n + 1)).stronglyMeasurable (indep_succ n)).trans ?_
  exact ae_of_all _ fun u => integral_step (n + 1)

lemma M_mart : Martingale M filt P :=
  martingale_of_condExp_sub_eq_zero_nat (fun n => (M_meas n).stronglyMeasurable) M_int
    condexp_zero

end W1

/-- W1: the simple random walk `G` is a.s. unbounded above and below (martingale argument). -/
lemma G_unbdd : ∀ᵐ u ∂P, ¬ BddBelow (Set.range fun n => (G u n : ℝ)) ∧
    ¬ BddAbove (Set.range fun n => (G u n : ℝ)) := by
  have hb : ∀ᵐ ω ∂P, ∀ i, |W1.M (i + 1) ω - W1.M i ω| ≤ ((1 : NNReal) : ℝ) :=
    ae_of_all _ fun u i => by rw [W1.M_succ_sub, W1.step_abs]; simp
  filter_upwards [W1.M_mart.bddAbove_range_iff_bddBelow_range hb,
    W1.M_mart.submartingale.bddAbove_iff_exists_tendsto hb] with u h1 h2
  have hna : ¬ BddAbove (Set.range fun n => W1.M n u) := by
    intro hA
    obtain ⟨c, hc⟩ := h2.1 hA
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hc) (1 / 2) (by norm_num)
    have e1 := hN N le_rfl
    have e2 := hN (N + 1) (by omega)
    have e3 := W1.M_succ_sub N u
    have e4 := W1.step_abs (u (N + 1))
    rw [Real.dist_eq] at e1 e2
    have a1 := abs_lt.1 e1
    have a2 := abs_lt.1 e2
    rcases (abs_eq zero_le_one).1 e4 with h | h
    · linarith
    · linarith
  have hnb : ¬ BddBelow (Set.range fun n => W1.M n u) := fun hB => hna (h1.2 hB)
  have hsub : (Set.range fun n => W1.M n u) ⊆ Set.range fun n => (G u n : ℝ) :=
    Set.range_subset_iff.2 fun n => ⟨n + 1, rfl⟩
  exact ⟨fun hB => hnb (BddBelow.mono hsub hB), fun hA => hna (BddAbove.mono hsub hA)⟩

namespace W2

def flp (i : I) : I := (i.1, !i.2)

def Φ (u : ℕ → I) : ℕ → I := fun n => flp (u n)

def A' (j : ℕ) : Set (ℕ → I) :=
  {u | ∃ t, u t = (true, false) ∧ G u t = j ∧ ∀ s ≤ t, G u s ≤ j}

lemma G_succ (u : ℕ → I) (n : ℕ) : G u (n + 1) = G u n + step (u n) := by
  simp [G, Finset.sum_range_succ]

lemma G_zero (u : ℕ → I) : G u 0 = 0 := by
  simp [G]

lemma G_Φ (u : ℕ → I) : G (Φ u) = G u := rfl

lemma flp_flp (i : I) : flp (flp i) = i := by
  simp [flp]

lemma measurable_flp : Measurable flp := measurable_of_countable _

lemma measurable_Φ : Measurable Φ :=
  measurable_pi_lambda _ (fun n => measurable_flp.comp (measurable_pi_apply n))

lemma ν_map_flp : ν.map flp = ν := by
  rw [Measure.ext_iff_singleton]
  intro x
  rw [Measure.map_apply measurable_flp (measurableSet_singleton x)]
  have : flp ⁻¹' {x} = {flp x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; rw [← h, flp_flp]
    · intro h; rw [h, flp_flp]
  rw [this]
  simp [ν]

lemma P_map_Φ : P.map Φ = P := by
  have h := Measure.infinitePi_map_pi (fun _ : ℕ => ν) (f := fun _ => flp)
    (fun _ => measurable_flp)
  simp only [ν_map_flp] at h
  exact h

lemma mem_A'_of_mem_A {j : ℕ} {u : ℕ → I} (h : u ∈ A j) : Φ u ∈ A' j := by
  simp only [A, A', Set.mem_ofPred_eq] at h ⊢
  obtain ⟨t, ht, hG, hle⟩ := h
  refine ⟨t, ?_, ?_, ?_⟩
  · simp [Φ, flp, ht]
  · rw [G_Φ]; exact hG
  · intro s hs; rw [G_Φ]; exact hle s hs

lemma mem_A_of_mem_A' {j : ℕ} {u : ℕ → I} (h : u ∈ A' j) : Φ u ∈ A j := by
  simp only [A, A', Set.mem_ofPred_eq] at h ⊢
  obtain ⟨t, ht, hG, hle⟩ := h
  refine ⟨t, ?_, ?_, ?_⟩
  · simp [Φ, flp, ht]
  · rw [G_Φ]; exact hG
  · intro s hs; rw [G_Φ]; exact hle s hs

lemma first_le {j : ℕ} {u : ℕ → I} {t t' : ℕ} (h1 : (u t).1 = true) (h2 : G u t = j)
    (h3 : ∀ s ≤ t', G u s ≤ j) : t' ≤ t := by
  by_contra hc
  have h4 := h3 (t + 1) (by omega)
  rw [G_succ, h2] at h4
  have h5 : step (u t) = 1 := by simp [step, h1]
  omega

lemma disj {j : ℕ} {u : ℕ → I} (h : u ∈ A j) (h' : u ∈ A' j) : False := by
  simp only [A, A', Set.mem_ofPred_eq] at h h'
  obtain ⟨t, ht, hG, hle⟩ := h
  obtain ⟨t', ht', hG', hle'⟩ := h'
  have e1 : t' ≤ t := first_le (by rw [ht]) hG hle'
  have e2 : t ≤ t' := first_le (by rw [ht']) hG' hle
  have e3 : t = t' := le_antisymm e2 e1
  subst e3
  rw [ht] at ht'
  simp at ht'

lemma cover {j : ℕ} {u : ℕ → I} (h : ¬ BddAbove (Set.range fun n => (G u n : ℝ))) :
    u ∈ A j ∪ A' j := by
  rw [not_bddAbove_iff] at h
  obtain ⟨y, ⟨n, rfl⟩, hy⟩ := h (j : ℝ)
  have hex : ∃ n, (j : ℤ) < G u n :=
    ⟨n, by exact_mod_cast (show ((j : ℕ) : ℝ) < (G u n : ℝ) from hy)⟩
  classical
  obtain ⟨τ, hτ, hτmin⟩ : ∃ τ, (j : ℤ) < G u τ ∧ ∀ m < τ, ¬ ((j : ℤ) < G u m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  rcases τ with _ | t
  · rw [G_zero] at hτ
    omega
  have hle : ∀ s ≤ t, G u s ≤ j := by
    intro s hs
    have := hτmin s (by omega)
    omega
  have hGt : G u t ≤ j := hle t le_rfl
  rw [G_succ] at hτ
  have hstep : (u t).1 = true := by
    by_contra hc
    have : step (u t) = -1 := by simp [step, hc]
    omega
  have hstep1 : step (u t) = 1 := by simp [step, hstep]
  have hGj : G u t = j := by omega
  rcases hb : (u t).2 with _ | _
  · refine Set.mem_union_right _ ?_
    simp only [A', Set.mem_ofPred_eq]
    exact ⟨t, Prod.ext hstep hb, hGj, hle⟩
  · refine Set.mem_union_left _ ?_
    simp only [A, Set.mem_ofPred_eq]
    exact ⟨t, Prod.ext hstep hb, hGj, hle⟩

end W2

/-- W2: each coordinate of a ρ-point is a fair bit. -/
lemma rho_marg (j : ℕ) :
    (4 : ℝ≥0∞)⁻¹ ≤ (P.map a) {x | x j = true} * (P.map a) {x | x j = false} := by
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  have hs1 : MeasurableSet {x : ℕ → Bool | x j = true} := by
    have h := (measurableSet_singleton true).preimage
      (measurable_pi_apply (X := fun _ : ℕ => Bool) j)
    exact h
  have hs2 : MeasurableSet {x : ℕ → Bool | x j = false} := by
    have h := (measurableSet_singleton false).preimage
      (measurable_pi_apply (X := fun _ : ℕ => Bool) j)
    exact h
  have hpre1 : a ⁻¹' {x | x j = true} = A j := by
    ext u; simp [a]
  have hpre2 : a ⁻¹' {x | x j = false} = (A j)ᶜ := by
    ext u; simp [a]
  rw [Measure.map_apply measurable_a hs1, Measure.map_apply measurable_a hs2, hpre1, hpre2]
  have h0 : P (A j ∪ W2.A' j)ᶜ = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp G_unbdd)
    intro u hu
    rw [Set.mem_ofPred_eq]
    intro hcon
    exact hu (W2.cover hcon.2)
  have hU : P (A j ∪ W2.A' j) = 1 :=
    (measure_congr (ae_eq_univ.mpr h0)).trans measure_univ
  have hle1 : P (W2.A' j) ≤ P (A j) := by
    calc P (W2.A' j) ≤ P (W2.Φ ⁻¹' A j) := measure_mono (fun u hu => W2.mem_A_of_mem_A' hu)
      _ ≤ (P.map W2.Φ) (A j) := Measure.le_map_apply W2.measurable_Φ.aemeasurable _
      _ = P (A j) := by rw [W2.P_map_Φ]
  have hle2 : P (A j) ≤ P (W2.A' j) := by
    calc P (A j) ≤ P (W2.Φ ⁻¹' W2.A' j) := measure_mono (fun u hu => W2.mem_A'_of_mem_A hu)
      _ ≤ (P.map W2.Φ) (W2.A' j) := Measure.le_map_apply W2.measurable_Φ.aemeasurable _
      _ = P (W2.A' j) := by rw [W2.P_map_Φ]
  have hle3 : P (W2.A' j) ≤ P (A j)ᶜ := measure_mono (fun u hu hA => W2.disj hA hu)
  have hsum : 1 ≤ P (A j) + P (W2.A' j) := hU.symm.le.trans (measure_union_le _ _)
  have hp : 2⁻¹ ≤ P (A j) := by
    rw [← one_div]
    apply ENNReal.div_le_of_le_mul
    calc (1 : ℝ≥0∞) ≤ P (A j) + P (W2.A' j) := hsum
      _ ≤ P (A j) + P (A j) := add_le_add le_rfl hle1
      _ = P (A j) * 2 := by rw [mul_two]
  have hq : 2⁻¹ ≤ P (A j)ᶜ := hp.trans (hle2.trans hle3)
  calc (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
          (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))]; norm_num
    _ ≤ P (A j) * P (A j)ᶜ := mul_le_mul' hp hq

/-- W3: two independent ρ-points differ in infinitely many coordinates with positive probability. -/
lemma rho_prod_S : 0 < ((P.map a).prod (P.map a)) {p | ∀ n, ∃ m ≥ n, p.1 m ≠ p.2 m} := by
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  have hρ : IsProbabilityMeasure (P.map a) :=
    Measure.isProbabilityMeasure_map measurable_a.aemeasurable
  have hEmeas : ∀ m : ℕ, MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 m ≠ p.2 m} := by
    intro m
    have h1 : Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) => p.1 m) :=
      (measurable_pi_apply m).comp measurable_fst
    have h2 : Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) => p.2 m) :=
      (measurable_pi_apply m).comp measurable_snd
    exact (measurableSet_eq_fun h1 h2).compl
  have hE : ∀ m : ℕ, (4 : ℝ≥0∞)⁻¹ ≤
      ((P.map a).prod (P.map a)) {p : (ℕ → Bool) × (ℕ → Bool) | p.1 m ≠ p.2 m} := by
    intro m
    calc (4 : ℝ≥0∞)⁻¹ ≤ (P.map a) {x | x m = true} * (P.map a) {x | x m = false} := rho_marg m
      _ = ((P.map a).prod (P.map a)) ({x | x m = true} ×ˢ {x | x m = false}) :=
          (Measure.prod_prod _ _).symm
      _ ≤ ((P.map a).prod (P.map a)) {p : (ℕ → Bool) × (ℕ → Bool) | p.1 m ≠ p.2 m} := by
          apply measure_mono
          rintro ⟨x, y⟩ ⟨hx, hy⟩
          change x m = true at hx
          change y m = false at hy
          change x m ≠ y m
          rw [hx, hy]
          decide
  let B : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)) := fun n => ⋃ m ≥ n, {p | p.1 m ≠ p.2 m}
  have hBmeas : ∀ n, MeasurableSet (B n) := fun n =>
    MeasurableSet.biUnion (Set.to_countable _) (fun m _ => hEmeas m)
  have hBanti : Antitone B := by
    intro n k hnk
    exact Set.biUnion_mono (fun m hm => le_trans hnk hm) (fun _ _ => le_rfl)
  have hB : ∀ n, (4 : ℝ≥0∞)⁻¹ ≤ ((P.map a).prod (P.map a)) (B n) := fun n =>
    (hE n).trans (measure_mono (Set.subset_biUnion_of_mem (u := fun m => {p : (ℕ → Bool) × (ℕ → Bool) | p.1 m ≠ p.2 m}) (le_refl n)))
  have hset : {p : (ℕ → Bool) × (ℕ → Bool) | ∀ n, ∃ m ≥ n, p.1 m ≠ p.2 m} = ⋂ n, B n := by
    ext p
    simp [B]
  rw [hset, hBanti.measure_iInter (fun n => (hBmeas n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact lt_of_lt_of_le (by norm_num) (le_iInf hB)

lemma w4_fwd_succ (u : ℕ → I) (x : ℕ → Bool) (n : ℕ) :
    OMA.S_mo_160258.forward F u x (n + 1) = F (u n) (OMA.S_mo_160258.forward F u x n) := rfl

lemma w4_G_succ (u : ℕ → I) (n : ℕ) : G u (n + 1) = G u n + step (u n) := by
  unfold G
  rw [Finset.sum_range_succ]

lemma w4_F_push (i : I) (h : i.1 = true) (z : ℕ → Bool) (m : ℕ) : F i z (m + 1) = z m := by
  simp [F, h]

lemma w4_F_push0 (i : I) (h : i.1 = true) (z : ℕ → Bool) : F i z 0 = i.2 := by
  simp [F, h]

lemma w4_F_pop (i : I) (h : i.1 = false) (z : ℕ → Bool) (m : ℕ) : F i z m = z (m + 1) := by
  simp [F, h]

lemma w4_step_push (i : I) (h : i.1 = true) : step i = 1 := by simp [step, h]

lemma w4_step_pop (i : I) (h : i.1 = false) : step i = -1 := by simp [step, h]

lemma w4_fd_push (i : I) (h : i.1 = true) (z w : ℕ → Bool) (d : ℕ)
    (hd : z d ≠ w d) (hlt : ∀ j < d, z j = w j) :
    F i z (d + 1) ≠ F i w (d + 1) ∧ ∀ j < d + 1, F i z j = F i w j := by
  refine ⟨by rw [w4_F_push i h, w4_F_push i h]; exact hd, fun j hj => ?_⟩
  rcases j with _ | j
  · rw [w4_F_push0 i h, w4_F_push0 i h]
  · rw [w4_F_push i h, w4_F_push i h]; exact hlt j (by omega)

lemma w4_fd_pop (i : I) (h : i.1 = false) (z w : ℕ → Bool) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : z d ≠ w d) (hlt : ∀ j < d, z j = w j) :
    F i z (d - 1) ≠ F i w (d - 1) ∧ ∀ j < d - 1, F i z j = F i w j := by
  refine ⟨by rw [w4_F_pop i h, w4_F_pop i h, Nat.sub_add_cancel hd1]; exact hd, fun j hj => ?_⟩
  rw [w4_F_pop i h, w4_F_pop i h]; exact hlt (j + 1) (by omega)

lemma w4_persist (x y : ℕ → Bool) (hxy : ∀ n, ∃ m ≥ n, x m ≠ y m) (u : ℕ → I) :
    ∀ n k, ∃ m ≥ k, OMA.S_mo_160258.forward F u x n m ≠ OMA.S_mo_160258.forward F u y n m := by
  intro n
  induction n with
  | zero => exact hxy
  | succ n ih =>
    intro k
    rw [w4_fwd_succ, w4_fwd_succ]
    cases h : (u n).1
    · obtain ⟨m, hm, hne⟩ := ih (k + 1)
      refine ⟨m - 1, by omega, ?_⟩
      rw [w4_F_pop _ h, w4_F_pop _ h, Nat.sub_add_cancel (by omega)]
      exact hne
    · obtain ⟨m, hm, hne⟩ := ih k
      refine ⟨m + 1, by omega, ?_⟩
      rw [w4_F_push _ h, w4_F_push _ h]
      exact hne

lemma w4_G_low (u : ℕ → I) : ∀ n : ℕ, -(n : ℤ) ≤ G u n := by
  intro n
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [w4_G_succ]
    have hs : -1 ≤ step (u n) := by unfold step; split_ifs <;> norm_num
    push_cast
    omega

/-- W4: deterministic forward analysis. -/
lemma forward_nonsync (x y : ℕ → Bool) (hxy : ∀ n, ∃ m ≥ n, x m ≠ y m) (u : ℕ → I)
    (hu : ¬ BddBelow (Set.range fun n => (G u n : ℝ))) :
    ¬ Tendsto (fun n => @dist _ ms.toDist (OMA.S_mo_160258.forward F u x n)
      (OMA.S_mo_160258.forward F u y n)) atTop (𝓝 0) := by
  intro hT
  have hev : ∀ᶠ n in atTop, @dist _ ms.toDist (OMA.S_mo_160258.forward F u x n)
      (OMA.S_mo_160258.forward F u y n) < 1 := (tendsto_order.1 hT).2 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have h0 : ∀ n ≥ N,
      OMA.S_mo_160258.forward F u x n 0 = OMA.S_mo_160258.forward F u y n 0 := by
    intro n hn
    by_contra hne
    have h1 := dist_eq_one (OMA.S_mo_160258.forward F u x n)
      (OMA.S_mo_160258.forward F u y n) hne
    have h2 := hN n hn
    linarith
  have hex : ∃ m, OMA.S_mo_160258.forward F u x N m ≠ OMA.S_mo_160258.forward F u y N m := by
    obtain ⟨m, -, hm⟩ := w4_persist x y hxy u N 0
    exact ⟨m, hm⟩
  have hstart : ∃ d : ℕ,
      OMA.S_mo_160258.forward F u x N d ≠ OMA.S_mo_160258.forward F u y N d ∧
      ∀ j < d, OMA.S_mo_160258.forward F u x N j = OMA.S_mo_160258.forward F u y N j := by
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
    by_contra hc
    exact Nat.find_min hex hj hc
  obtain ⟨d0, hd0ne, hd0lt⟩ := hstart
  have key : ∀ k, ∃ d : ℕ,
      OMA.S_mo_160258.forward F u x (N + k) d ≠ OMA.S_mo_160258.forward F u y (N + k) d ∧
      (∀ j < d, OMA.S_mo_160258.forward F u x (N + k) j =
        OMA.S_mo_160258.forward F u y (N + k) j) ∧
      (d : ℤ) = (d0 : ℤ) + G u (N + k) - G u N := by
    intro k
    induction k with
    | zero => exact ⟨d0, hd0ne, hd0lt, by simp⟩
    | succ k ih =>
      obtain ⟨d, hdne, hdlt, hdeq⟩ := ih
      have hd1 : 1 ≤ d := by
        by_contra hc
        have hd : d = 0 := by omega
        subst hd
        exact hdne (h0 (N + k) (by omega))
      rw [show N + (k + 1) = N + k + 1 by omega, w4_fwd_succ, w4_fwd_succ, w4_G_succ]
      cases h : (u (N + k)).1
      · obtain ⟨h1, h2⟩ := w4_fd_pop _ h _ _ d hd1 hdne hdlt
        refine ⟨d - 1, h1, h2, ?_⟩
        rw [w4_step_pop _ h]
        omega
      · obtain ⟨h1, h2⟩ := w4_fd_push _ h _ _ d hdne hdlt
        refine ⟨d + 1, h1, h2, ?_⟩
        rw [w4_step_push _ h]
        push_cast
        omega
  apply hu
  refine ⟨((min (G u N - (d0 : ℤ)) (-(N : ℤ)) : ℤ) : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hb : min (G u N - (d0 : ℤ)) (-(N : ℤ)) ≤ G u n := by
    rcases le_or_gt N n with hn | hn
    · obtain ⟨d, -, -, hdeq⟩ := key (n - N)
      rw [show N + (n - N) = n by omega] at hdeq
      have : G u N - (d0 : ℤ) ≤ G u n := by omega
      exact (min_le_left _ _).trans this
    · have := w4_G_low u n
      have : -(N : ℤ) ≤ G u n := by omega
      exact (min_le_right _ _).trans this
  have hc : ((min (G u N - (d0 : ℤ)) (-(N : ℤ)) : ℤ) : ℝ) ≤ ((G u n : ℤ) : ℝ) :=
    Int.cast_le.mpr hb
  exact hc

lemma final (key : ∀ᵐ t ∂(((P.map a).prod (P.map a)).prod P),
    Tendsto (fun n => @dist _ ms.toDist (OMA.S_mo_160258.forward F t.2 t.1.1 n)
      (OMA.S_mo_160258.forward F t.2 t.1.2 n)) atTop (𝓝 0)) : False := by
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  rw [ae_iff] at key
  have hsub : {p : (ℕ → Bool) × (ℕ → Bool) | ∀ n, ∃ m ≥ n, p.1 m ≠ p.2 m} ×ˢ
      {u : ℕ → I | ¬ BddBelow (Set.range fun n => (G u n : ℝ))} ⊆
      {t | ¬ Tendsto (fun n => @dist _ ms.toDist (OMA.S_mo_160258.forward F t.2 t.1.1 n)
        (OMA.S_mo_160258.forward F t.2 t.1.2 n)) atTop (𝓝 0)} := by
    rintro ⟨⟨x, y⟩, u⟩ ⟨hS, hT⟩
    exact forward_nonsync x y hS u hT
  have hc : P {u : ℕ → I | ¬ BddBelow (Set.range fun n => (G u n : ℝ))}ᶜ = 0 := by
    have := G_unbdd
    rw [ae_iff] at this
    refine measure_mono_null ?_ this
    intro u hu h'
    exact hu h'.1
  have hT : P {u : ℕ → I | ¬ BddBelow (Set.range fun n => (G u n : ℝ))} = 1 := by
    rw [measure_congr (ae_eq_univ.mpr hc), measure_univ]
  have h1 := (measure_mono (μ := ((P.map a).prod (P.map a)).prod P) hsub).trans key.le
  rw [Measure.prod_prod, hT, mul_one] at h1
  exact (rho_prod_S).ne' (le_antisymm h1 bot_le)

end MO160258

theorem OMA.solution : type_of% @OMA.S_mo_160258.main := by
  intro h
  have key := @h (ℕ → Bool) MO160258.I MO160258.ms MO160258.compact_ms MeasurableSpace.pi
    MO160258.borel_ms _ MO160258.ν _ MO160258.F MO160258.continuous_F MO160258.measurable_F
    MO160258.a MO160258.measurable_a (ae_of_all _ MO160258.a_inv)
  exact MO160258.final key
