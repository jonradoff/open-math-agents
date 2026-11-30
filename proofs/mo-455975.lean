import OMAStatements.S_mo_455975

namespace MO455975Witness

/-- A well-ordered type with a top element and more than continuum many points. -/
abbrev T : Type := (Order.succ (Order.succ Cardinal.continuum.{0}).ord).ToType

noncomputable instance instTopT : TopologicalSpace T := Preorder.topology T

instance instOrdTopT : OrderTopology T := ⟨rfl⟩

/-- The witness: the points of `T` that are G-delta in `T`, with the subspace topology. -/
abbrev X : Type := {x : T // IsGδ ({x} : Set T)}

lemma isOpen_Iic_T (a : T) : IsOpen (Set.Iic a) := by
  by_cases h : IsMax a
  · have : Set.Iic a = Set.univ := by
      refine Set.eq_univ_of_forall fun b => ?_
      rcases le_total b a with hb | hb
      · exact hb
      · exact h hb
    rw [this]
    exact isOpen_univ
  · rw [← Order.Iio_succ_of_not_isMax h]
    exact isOpen_Iio

lemma isOpen_singleton_succ_T (t : T) (ht : ¬ IsMax t) :
    IsOpen ({Order.succ t} : Set T) := by
  have : ({Order.succ t} : Set T) = Set.Ioi t ∩ Set.Iic (Order.succ t) := by
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
    constructor
    · rintro rfl
      exact ⟨Order.lt_succ_of_not_isMax ht, le_rfl⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm h2 ((Order.succ_le_iff_of_not_isMax ht).2 h1)
  rw [this]
  exact isOpen_Ioi.inter (isOpen_Iic_T _)

/-- The least strict upper bound of a strictly increasing sequence. -/
noncomputable def supT (d : ℕ → T) (hd : StrictMono d) : T :=
  (wellFounded_lt (α := T)).min {y : T | ∀ n, d n < y}
    ⟨⊤, fun n => (hd (Nat.lt_succ_self n)).trans_le le_top⟩

lemma lt_supT (d : ℕ → T) (hd : StrictMono d) (n : ℕ) : d n < supT d hd :=
  (wellFounded_lt (α := T)).min_mem {y : T | ∀ n, d n < y}
    ⟨⊤, fun n => (hd (Nat.lt_succ_self n)).trans_le le_top⟩ n

lemma supT_le (d : ℕ → T) (hd : StrictMono d) {y : T} (hy : ∀ n, d n < y) : supT d hd ≤ y :=
  (wellFounded_lt (α := T)).min_le (s := {y : T | ∀ n, d n < y}) hy

lemma isGδ_supT (d : ℕ → T) (hd : StrictMono d) : IsGδ ({supT d hd} : Set T) := by
  have : ({supT d hd} : Set T) = Set.Iic (supT d hd) ∩ ⋂ n, Set.Ioi (d n) := by
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Iic, Set.mem_iInter,
      Set.mem_Ioi]
    constructor
    · rintro rfl
      exact ⟨le_rfl, lt_supT d hd⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm h1 (supT_le d hd h2)
  rw [this]
  exact (isOpen_Iic_T _).isGδ.inter (IsGδ.iInter_of_isOpen fun n => isOpen_Ioi)

lemma tendsto_supT (d : ℕ → T) (hd : StrictMono d) :
    Filter.Tendsto d Filter.atTop (nhds (supT d hd)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hex : ∃ n, a ≤ d n := by
      by_contra hcon
      have hall : ∀ n, d n < a := fun n => not_le.1 fun h => hcon ⟨n, h⟩
      exact absurd (supT_le d hd hall) (not_le.2 ha)
    obtain ⟨n, hn⟩ := hex
    rw [Filter.eventually_atTop]
    exact ⟨n + 1, fun m hm => hn.trans_lt (hd (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hm))⟩
  · intro a ha
    exact Filter.Eventually.of_forall fun n => (lt_supT d hd n).trans ha

lemma exists_strictMono_in (D : Set X) (hD : D.Infinite) :
    ∃ d : ℕ → X, StrictMono (fun n => (d n : T)) ∧ ∀ n, d n ∈ D := by
  let e := hD.natEmbedding D
  let f : ℕ → T := fun n => ((e n : X) : T)
  have hf : Function.Injective f := by
    intro a b hab
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact hab
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) f
  · refine ⟨fun n => (e (g n) : X), ?_, fun n => (e (g n)).2⟩
    intro m n hmn
    exact hg m n hmn
  · exfalso
    have hanti : ∀ n, f (g (n + 1)) < f (g n) := by
      intro n
      have h1 := hg n (n + 1) (Nat.lt_succ_self n)
      have h2 : f (g (n + 1)) ≠ f (g n) := by
        intro h
        have := g.injective (hf h)
        omega
      exact lt_of_le_of_ne (not_lt.1 h1) h2
    obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) (fun n => f (g n))
    exact hn (hanti n)

lemma countableExtent_X : OMA.S_mo_455975.CountableExtent X := by
  intro D hDc hDd
  by_contra hcount
  have hinf : D.Infinite := fun hfin => hcount hfin.countable
  obtain ⟨d, hd, hdD⟩ := exists_strictMono_in D hinf
  let p : X := ⟨supT (fun n => (d n : T)) hd, isGδ_supT _ hd⟩
  have hlim : Filter.Tendsto d Filter.atTop (nhds p) := by
    rw [tendsto_subtype_rng]
    exact tendsto_supT _ hd
  have hpD : p ∈ D := hDc.mem_of_tendsto hlim (Filter.Eventually.of_forall hdD)
  have hopen : IsOpen ({⟨p, hpD⟩} : Set D) := isOpen_discrete _
  obtain ⟨t, ht, hteq⟩ := isOpen_induced_iff.1 hopen
  have hpt : p ∈ t := by
    have : (⟨p, hpD⟩ : D) ∈ Subtype.val ⁻¹' t := by
      rw [hteq]
      exact Set.mem_singleton _
    exact this
  obtain ⟨n, hn⟩ := (hlim.eventually_mem (ht.mem_nhds hpt)).exists
  have hmem : (⟨d n, hdD n⟩ : D) ∈ Subtype.val ⁻¹' t := hn
  rw [hteq] at hmem
  have heq : d n = p := congrArg Subtype.val hmem
  have hlt : (d n : T) < supT (fun n => (d n : T)) hd := lt_supT _ hd n
  have : (d n : T) = supT (fun n => (d n : T)) hd := congrArg Subtype.val heq
  exact (ne_of_lt hlt) this

lemma pointsGδ_X : OMA.S_mo_455975.PointsGδ X := by
  intro x
  have h : ({x} : Set X) = Subtype.val ⁻¹' ({x.1} : Set T) := by
    ext y
    simp [Subtype.ext_iff]
  rw [h]
  exact IsGδ.preimage continuous_subtype_val x.2

open Classical in
/-- Successor map, with `none` at the top element. -/
noncomputable def succMap (t : T) : Option X :=
  if h : IsMax t then none else some ⟨Order.succ t, (isOpen_singleton_succ_T t h).isGδ⟩

lemma succMap_of_isMax {t : T} (h : IsMax t) : succMap t = none := dif_pos h

lemma succMap_of_not_isMax {t : T} (h : ¬ IsMax t) :
    succMap t = some ⟨Order.succ t, (isOpen_singleton_succ_T t h).isGδ⟩ := dif_neg h

lemma succMap_injective : Function.Injective succMap := by
  intro a b hab
  by_cases ha : IsMax a <;> by_cases hb : IsMax b
  · rcases le_total a b with h | h
    · exact le_antisymm h (ha h)
    · exact le_antisymm (hb h) h
  · rw [succMap_of_isMax ha, succMap_of_not_isMax hb] at hab
    exact absurd hab.symm (Option.some_ne_none _)
  · rw [succMap_of_not_isMax ha, succMap_of_isMax hb] at hab
    exact absurd hab (Option.some_ne_none _)
  · rw [succMap_of_not_isMax ha, succMap_of_not_isMax hb] at hab
    have := congrArg Subtype.val (Option.some_injective _ hab)
    exact (Order.succ_eq_succ_iff_of_not_isMax ha hb).1 this

lemma card_X : Cardinal.continuum < Cardinal.mk X := by
  have h1 : Cardinal.mk T ≤ Cardinal.mk X + 1 := by
    rw [← Cardinal.mk_option]
    exact Cardinal.mk_le_of_injective succMap_injective
  have h2 : Cardinal.mk T = Order.succ Cardinal.continuum.{0} + 1 := by
    rw [Cardinal.mk_toType, Order.succ_eq_add_one (Order.succ Cardinal.continuum.{0}).ord,
      Ordinal.card_add_one, Cardinal.card_ord]
  by_contra hlt
  have hle : Cardinal.mk X ≤ Cardinal.continuum.{0} := not_lt.1 hlt
  have h3 : Cardinal.mk X + 1 ≤ Cardinal.continuum.{0} := by
    calc Cardinal.mk X + 1 ≤ Cardinal.continuum.{0} + 1 := by gcongr
      _ = Cardinal.continuum.{0} := Cardinal.add_one_of_aleph0_le Cardinal.aleph0_le_continuum
  have h4 : Order.succ Cardinal.continuum.{0} ≤ Cardinal.continuum.{0} := by
    calc Order.succ Cardinal.continuum.{0} ≤ Order.succ Cardinal.continuum.{0} + 1 :=
          le_self_add
      _ = Cardinal.mk T := h2.symm
      _ ≤ Cardinal.mk X + 1 := h1
      _ ≤ Cardinal.continuum.{0} := h3
  exact absurd h4 (not_le.2 (Order.lt_succ _))

end MO455975Witness

theorem OMA.solution : type_of% @OMA.S_mo_455975.main := by
  exact ⟨MO455975Witness.X, inferInstance, inferInstance, MO455975Witness.countableExtent_X,
    MO455975Witness.pointsGδ_X, MO455975Witness.card_X⟩
