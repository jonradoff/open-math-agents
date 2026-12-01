import OMAStatements.S_mo_218464

open Topology Filter

namespace OMAPf218464

/-- The ternary shift on the Cantor set, cut at one half. -/
noncomputable def tmap (x : ℝ) : ℝ := if x ≤ 1 / 2 then 3 * x else 3 * x - 2

lemma half_not_mem : (1 / 2 : ℝ) ∉ cantorSet := by
  intro h
  rw [cantorSet_eq_union_halves] at h
  rcases h with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
  · have h01 := cantorSet_subset_unitInterval hy
    simp only [Set.mem_Icc] at h01
    simp only at hxy
    linarith [h01.2]
  · have h01 := cantorSet_subset_unitInterval hy
    simp only [Set.mem_Icc] at h01
    simp only at hxy
    linarith [h01.1]

lemma tmap_mem {x : ℝ} (hx : x ∈ cantorSet) : tmap x ∈ cantorSet := by
  rw [cantorSet_eq_union_halves] at hx
  rcases hx with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
  · have h01 := cantorSet_subset_unitInterval hy
    simp only [Set.mem_Icc] at h01
    simp only at hxy
    subst hxy
    have hle : y / 3 ≤ 1 / 2 := by linarith
    rw [tmap, if_pos hle]
    convert hy using 1
    ring
  · have h01 := cantorSet_subset_unitInterval hy
    simp only [Set.mem_Icc] at h01
    simp only at hxy
    subst hxy
    have hgt : ¬ ((2 + y) / 3 ≤ 1 / 2) := not_le.mpr (by linarith)
    rw [tmap, if_neg hgt]
    convert hy using 1
    ring

/-- The shift as a self-map of the Cantor set. -/
noncomputable def tsh : cantorSet → cantorSet := fun x => ⟨tmap x.1, tmap_mem x.2⟩

lemma tsh_cont : Continuous tsh := by
  have h : Continuous (fun x : cantorSet => tmap x.1) := by
    show Continuous (fun x : cantorSet => if x.1 ≤ 1 / 2 then 3 * x.1 else 3 * x.1 - 2)
    apply continuous_if_le continuous_subtype_val continuous_const
    · exact (continuous_const.mul continuous_subtype_val).continuousOn
    · exact ((continuous_const.mul continuous_subtype_val).sub continuous_const).continuousOn
    · intro x hx
      exact absurd (hx ▸ x.2) half_not_mem
  exact h.subtype_mk _

/-- The point of the Cantor set with ternary digits `2` where `d` is true and `0` elsewhere. -/
noncomputable def pt (d : ℕ → Bool) : ℝ := Real.ofDigits (fun i => cond (d i) (2 : Fin 3) 0)

lemma pt_mem (d : ℕ → Bool) : pt d ∈ cantorSet := ofDigits_bool_to_fin_three_mem_cantorSet d

lemma pt_nonneg (d : ℕ → Bool) : 0 ≤ pt d := Real.ofDigits_nonneg _

lemma pt_le_one (d : ℕ → Bool) : pt d ≤ 1 := Real.ofDigits_le_one _

lemma pt_split_t {d : ℕ → Bool} (h : d 0 = true) :
    pt d = 2 / 3 + pt (fun i => d (i + 1)) / 3 := by
  unfold pt
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp [Real.ofDigitsTerm, h]
  ring

lemma pt_split_f {d : ℕ → Bool} (h : d 0 = false) :
    pt d = pt (fun i => d (i + 1)) / 3 := by
  unfold pt
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp [Real.ofDigitsTerm, h]
  ring

lemma pt_hi {d : ℕ → Bool} (h : d 0 = true) : 2 / 3 ≤ pt d := by
  rw [pt_split_t h]
  linarith [pt_nonneg (fun i => d (i + 1))]

lemma pt_lo {d : ℕ → Bool} (h : d 0 = false) : pt d ≤ 1 / 3 := by
  rw [pt_split_f h]
  linarith [pt_le_one (fun i => d (i + 1))]

lemma tmap_pt (d : ℕ → Bool) : tmap (pt d) = pt (fun i => d (i + 1)) := by
  cases h : d 0
  · rw [pt_split_f h]
    have h1 := pt_le_one (fun i => d (i + 1))
    rw [tmap, if_pos (by linarith)]
    ring
  · rw [pt_split_t h]
    have h0 := pt_nonneg (fun i => d (i + 1))
    rw [tmap, if_neg (not_le.mpr (by linarith))]
    ring

lemma iter_pt (n : ℕ) : ∀ (d : ℕ → Bool) (y : cantorSet), y.1 = pt d →
    (tsh^[n] y).1 = pt (fun i => d (i + n)) := by
  induction n with
  | zero => intro d y hy; simpa using hy
  | succ n ih =>
    intro d y hy
    rw [Function.iterate_succ_apply]
    have h1 : (tsh y).1 = pt (fun i => d (i + 1)) := by
      show tmap y.1 = _
      rw [hy, tmap_pt]
    rw [ih _ _ h1]
    congr 1

instance cantorCompact : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

end OMAPf218464

open OMAPf218464

theorem OMA.solution : type_of% @OMA.S_mo_218464.main := by
  let g : ℕ+ → (cantorSet → cantorSet) := fun n => tsh^[(n : ℕ)]
  have hlim : ∀ p : Ultrafilter ℕ+, Tendsto g (p : Filter ℕ+) (𝓝 (Ultrafilter.extend g p)) := by
    intro p
    have h := (ultrafilter_extend_eq_iff (f := g) (b := p) (c := Ultrafilter.extend g p)).mp rfl
    rw [Ultrafilter.coe_map] at h
    exact h
  refine ⟨Ultrafilter.extend g, ?_, ?_⟩
  · refine ((continuous_ultrafilter_extend g).isClosedEmbedding ?_).isEmbedding
    intro p q hpq
    by_contra hne
    obtain ⟨A, hAp, hAq⟩ : ∃ A : Set ℕ+, A ∈ p ∧ A ∉ q := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      exact hne (Ultrafilter.eq_of_le (fun A hA => h A hA)).symm
    classical
    let d : ℕ → Bool := fun k => decide (∃ n ∈ A, (n : ℕ) = k)
    let x : cantorSet := ⟨pt d, pt_mem d⟩
    have key : ∀ n : ℕ+, (g n x).1 = pt (fun i => d (i + n)) := fun n => iter_pt n d x rfl
    have hp : 2 / 3 ≤ (Ultrafilter.extend g p x).1 := by
      have hS : IsClosed {y : cantorSet | 2 / 3 ≤ y.1} :=
        isClosed_le continuous_const continuous_subtype_val
      refine hS.mem_of_tendsto (tendsto_pi_nhds.1 (hlim p) x) (Filter.mem_of_superset hAp ?_)
      intro n hn
      show 2 / 3 ≤ (g n x).1
      rw [key n]
      apply pt_hi
      simp only [zero_add, d, decide_eq_true_eq]
      exact ⟨n, hn, rfl⟩
    have hq : (Ultrafilter.extend g q x).1 ≤ 1 / 3 := by
      have hS : IsClosed {y : cantorSet | y.1 ≤ 1 / 3} :=
        isClosed_le continuous_subtype_val continuous_const
      have hAc : Aᶜ ∈ q := Ultrafilter.compl_mem_iff_notMem.2 hAq
      refine hS.mem_of_tendsto (tendsto_pi_nhds.1 (hlim q) x) (Filter.mem_of_superset hAc ?_)
      intro n hn
      show (g n x).1 ≤ 1 / 3
      rw [key n]
      apply pt_lo
      simp only [zero_add, d, decide_eq_false_iff_not, not_exists, not_and]
      intro m hm hmn
      exact hn (PNat.coe_injective hmn ▸ hm)
    rw [hpq] at hp
    linarith
  · intro p q
    apply ultrafilter_extend_eq_iff.mpr
    rw [Ultrafilter.coe_map]
    change Tendsto g _ _
    rw [tendsto_pi_nhds]
    intro x
    rw [tendsto_nhds]
    intro U hU hzU
    have h1 : ∀ᶠ m in (p : Filter ℕ+), g m (Ultrafilter.extend g q x) ∈ U :=
      tendsto_nhds.1 (tendsto_pi_nhds.1 (hlim p) (Ultrafilter.extend g q x)) U hU hzU
    have h2 : ∀ᶠ m in (p : Filter ℕ+), ∀ᶠ n in (q : Filter ℕ+), g (m + n) x ∈ U := by
      filter_upwards [h1] with m hm
      have hopen : IsOpen ((tsh^[(m : ℕ)]) ⁻¹' U) := hU.preimage (tsh_cont.iterate _)
      have h3 := tendsto_nhds.1 (tendsto_pi_nhds.1 (hlim q) x) _ hopen hm
      filter_upwards [h3] with n hn
      show (tsh^[((m + n : ℕ+) : ℕ)]) x ∈ U
      rw [PNat.add_coe, Function.iterate_add_apply]
      exact hn
    exact (Ultrafilter.eventually_add p q _).2 h2
