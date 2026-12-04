import OMAStatements.S_mo_330890

namespace MoProof330890

open OMA.S_mo_330890

/-- At most `C(|V| - |T|, r - |T|)` of the `r`-subsets of `V` contain a fixed finset `T`. -/
theorem supersets_card_le {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (r : ℕ) :
    ((Finset.univ.powersetCard r).filter (fun S => T ⊆ S)).card ≤
      (Fintype.card V - T.card).choose (r - T.card) := by
  have hcard : ((Finset.univ : Finset V) \ T).card = Fintype.card V - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
  rw [← hcard, ← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun S => S \ T)
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl T), ?_⟩
    show (S \ T).card = r - T.card
    rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
  · intro S1 hS1 S2 hS2 h12
    rw [Finset.mem_coe, Finset.mem_filter] at hS1 hS2
    have h12' : S1 \ T = S2 \ T := h12
    calc S1 = S1 \ T ∪ T := (Finset.sdiff_union_of_subset hS1.2).symm
      _ = S2 \ T ∪ T := by rw [h12']
      _ = S2 := Finset.sdiff_union_of_subset hS2.2

/-- Part one: every `R`-subset carries a monochromatic `n`-subset, and each `n`-subset lies in
`C(N - n, R - n)` of the `R`-subsets. -/
theorem part_one (k n R N : ℕ) (hR : RamseyAt k n R) (c : Finset (Fin N) → Bool) :
    N.choose R ≤ (monoSets k n c).card * (N - n).choose (R - n) := by
  classical
  have key : ∀ S : Finset (Fin N), S.card = R → ∃ T ∈ monoSets k n c, T ⊆ S := by
    intro S hS
    obtain ⟨T', hT'card, b, hb⟩ := hR (fun e => c (e.map (S.orderEmbOfFin hS).toEmbedding))
    refine ⟨T'.map (S.orderEmbOfFin hS).toEmbedding, ?_, ?_⟩
    · unfold monoSets
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hT'card]⟩, b, ?_⟩
      intro e he hek
      obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp he
      exact hb u hu (by rw [Finset.card_map] at hek; exact hek)
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact Finset.orderEmbOfFin_mem S hS y
  have hcardT : ∀ T ∈ monoSets k n c, T.card = n := by
    intro T hT
    unfold monoSets at hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    exact hT.1.2
  have hsub : (Finset.univ : Finset (Fin N)).powersetCard R ⊆ (monoSets k n c).biUnion
      (fun T => ((Finset.univ : Finset (Fin N)).powersetCard R).filter (fun S => T ⊆ S)) := by
    intro S hS
    obtain ⟨T, hT, hTS⟩ := key S (Finset.mem_powersetCard.mp hS).2
    exact Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_filter.mpr ⟨hS, hTS⟩⟩
  have hN : N.choose R = ((Finset.univ : Finset (Fin N)).powersetCard R).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hN]
  refine le_trans (Finset.card_le_card hsub)
    (Finset.card_biUnion_le_card_mul _ _ ((N - n).choose (R - n)) ?_)
  intro T hT
  have := supersets_card_le T R
  rwa [Fintype.card_fin, hcardT T hT] at this

/-- The embedding of `Fin m` as the part `i` of the blow-up `Fin h × Fin m`. -/
def pairEmb (h m : ℕ) (i : Fin h) : Fin m ↪ Fin h × Fin m :=
  ⟨fun j => (i, j), fun a b hab => by simpa using hab⟩

/-- The two-element subsets of `Fin h × Fin m` that lie inside one part. -/
def pairSets (h m : ℕ) : Finset (Finset (Fin h × Fin m)) :=
  Finset.univ.biUnion (fun i => ((Finset.univ : Finset (Fin m)).powersetCard 2).image
    (fun t => t.map (pairEmb h m i)))

theorem pairSets_card (h m : ℕ) : (pairSets h m).card ≤ h * m.choose 2 := by
  unfold pairSets
  have := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin h))
    (fun i => ((Finset.univ : Finset (Fin m)).powersetCard 2).image
      (fun t => t.map (pairEmb h m i))) (m.choose 2) (by
        intro i _
        calc _ ≤ ((Finset.univ : Finset (Fin m)).powersetCard 2).card := Finset.card_image_le
          _ = m.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem pairSets_card_eq (h m : ℕ) : ∀ p ∈ pairSets h m, p.card = 2 := by
  intro p hp
  unfold pairSets at hp
  rw [Finset.mem_biUnion] at hp
  obtain ⟨i, -, hi⟩ := hp
  rw [Finset.mem_image] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  rw [Finset.card_map, (Finset.mem_powersetCard.mp ht).2]

theorem pair_mem (h m : ℕ) (x y : Fin h × Fin m) (hxy : x.1 = y.1) (hne : x ≠ y) :
    ({x, y} : Finset (Fin h × Fin m)) ∈ pairSets h m := by
  unfold pairSets
  rw [Finset.mem_biUnion]
  refine ⟨x.1, Finset.mem_univ _, ?_⟩
  rw [Finset.mem_image]
  refine ⟨{x.2, y.2}, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (fun h2 => hne (Prod.ext hxy h2))⟩
  · rw [Finset.map_insert, Finset.map_singleton]
    have e1 : pairEmb h m x.1 x.2 = x := rfl
    have e2 : pairEmb h m x.1 y.2 = y := Prod.ext hxy rfl
    rw [e1, e2]

/-- Part two: colour a `k`-set of the blow-up by the colour of its projection under a colouring
of `Fin h` without monochromatic `n`-sets; a monochromatic `n`-set then has two points in one part. -/
theorem part_two (k n h : ℕ) (hh : ¬ RamseyAt k n h) (m : ℕ) :
    ∃ c : Finset (Fin h × Fin m) → Bool,
      (monoSets k n c).card ≤ (h * m.choose 2) * (h * m - 2).choose (n - 2) := by
  classical
  unfold RamseyAt at hh
  push Not at hh
  obtain ⟨c0, hc0⟩ := hh
  refine ⟨fun e => c0 (e.image Prod.fst), ?_⟩
  have key : ∀ s ∈ monoSets k n (fun e => c0 (e.image Prod.fst)),
      ∃ p ∈ pairSets h m, p ⊆ s := by
    intro s hs
    unfold monoSets at hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨-, hscard⟩, b, hb⟩ := hs
    by_contra hcon
    push Not at hcon
    have hinj : Set.InjOn Prod.fst (s : Set (Fin h × Fin m)) := by
      intro x hx y hy hxy
      by_contra hne
      apply hcon ({x, y} : Finset (Fin h × Fin m)) (pair_mem h m x y hxy hne)
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    apply hc0 (s.image Prod.fst) (by rw [Finset.card_image_of_injOn hinj, hscard])
    refine ⟨b, ?_⟩
    intro e' he' hek
    have hes : s.filter (fun x => x.1 ∈ e') ⊆ s := Finset.filter_subset _ _
    have himg : (s.filter (fun x => x.1 ∈ e')).image Prod.fst = e' := by
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (he' hy)
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩, rfl⟩
    have hecard : (s.filter (fun x => x.1 ∈ e')).card = k := by
      rw [← Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hes)), himg, hek]
    have := hb _ hes hecard
    rw [← himg]
    exact this
  have hsub : monoSets k n (fun e => c0 (e.image Prod.fst)) ⊆ (pairSets h m).biUnion
      (fun p => ((Finset.univ : Finset (Fin h × Fin m)).powersetCard n).filter
        (fun S => p ⊆ S)) := by
    intro s hs
    obtain ⟨p, hp, hps⟩ := key s hs
    have hs' := hs
    unfold monoSets at hs'
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs').1, hps⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans
    (Finset.card_biUnion_le_card_mul _ _ ((h * m - 2).choose (n - 2)) ?_) ?_)
  · intro p hp
    have := supersets_card_le p n
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pairSets_card_eq h m p hp] at this
  · exact Nat.mul_le_mul (pairSets_card h m) le_rfl

end MoProof330890

theorem OMA.solution : type_of% @OMA.S_mo_330890.main := by
  intro k n _ _
  exact ⟨fun R N _ _ hR c => MoProof330890.part_one k n R N hR c,
    fun h hh m => MoProof330890.part_two k n h hh m⟩
