import OMAStatements.S_mo_265999

open scoped BigOperators

namespace P265999

open OMA.S_mo_265999

abbrev IsMatch {a b : ℕ} (M : Finset (Fin a × Fin b)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

def mof {a b q : ℕ} (c : Fin a ⊕ Fin b → Fin q) : Finset (Fin a × Fin b) :=
  Finset.univ.filter (fun p => c (Sum.inl p.1) = c (Sum.inr p.2))

theorem mem_mof {a b q : ℕ} (c : Fin a ⊕ Fin b → Fin q) (p : Fin a × Fin b) :
    p ∈ mof c ↔ c (Sum.inl p.1) = c (Sum.inr p.2) := by
  simp [mof]

theorem mof_isMatch {a b q : ℕ} (A : Fin a → Fin b → Bool) (c : Fin a ⊕ Fin b → Fin q)
    (hc : Proper A c) : (∀ e ∈ mof c, A e.1 e.2 = true) ∧ IsMatch (mof c) := by
  obtain ⟨hL, hR, hA⟩ := hc
  refine ⟨fun e he => hA e.1 e.2 ((mem_mof c e).1 he), ?_⟩
  intro e he f hf hne
  rw [mem_mof] at he hf
  refine ⟨fun h1 => hne ?_, fun h2 => hne ?_⟩
  · have h2 : e.2 = f.2 := hR (show c (Sum.inr e.2) = c (Sum.inr f.2) by rw [← he, ← hf, h1])
    exact Prod.ext h1 h2
  · have h1 : e.1 = f.1 := hL (show c (Sum.inl e.1) = c (Sum.inl f.1) by rw [he, hf, h2])
    exact Prod.ext h1 h2

theorem card_le_of_isMatch {a b : ℕ} (M : Finset (Fin a × Fin b)) (hM : IsMatch M) :
    M.card ≤ min a b := by
  have h1 : (M.image Prod.fst).card = M.card := Finset.card_image_of_injOn (fun e he f hf h => by
    by_contra hne; exact (hM e he f hf hne).1 h)
  have h2 : (M.image Prod.snd).card = M.card := Finset.card_image_of_injOn (fun e he f hf h => by
    by_contra hne; exact (hM e he f hf hne).2 h)
  have h3 := Finset.card_le_univ (M.image Prod.fst)
  have h4 := Finset.card_le_univ (M.image Prod.snd)
  simp only [Fintype.card_fin] at h3 h4
  exact le_min (by omega) (by omega)

open Classical in
theorem fibre_card {a b q : ℕ} (A : Fin a → Fin b → Bool) (M : Finset (Fin a × Fin b))
    (hM : IsMatch M) (hA : ∀ e ∈ M, A e.1 e.2 = true) :
    ((Finset.univ.filter (Proper (q := q) A)).filter (fun c => mof c = M)).card =
      q.descFactorial (a + b - M.card) := by
  classical
  have hl : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f := by
    intro e he f hf hh
    by_contra hn
    exact (hM e he f hf hn).1 hh
  have hr : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f := by
    intro e he f hf hh
    by_contra hn
    exact (hM e he f hf hn).2 hh
  let U := {j : Fin b // ¬ ∃ i, (i, j) ∈ M}
  let T := Fin a ⊕ U
  let pi : Fin a ⊕ Fin b → T := fun x =>
    match x with
    | Sum.inl i => Sum.inl i
    | Sum.inr j => if h : ∃ i, (i, j) ∈ M then Sum.inl (Classical.choose h)
        else Sum.inr ⟨j, h⟩
  let r : T → Fin a ⊕ Fin b := Sum.elim Sum.inl (fun j => Sum.inr j.val)
  have hpr : ∀ t, pi (r t) = t := by
    intro t
    cases t with
    | inl i => rfl
    | inr j => simp [r, pi, j.property]
  have cross : ∀ i j, pi (Sum.inl i) = pi (Sum.inr j) ↔ (i, j) ∈ M := by
    intro i j
    by_cases hj : ∃ i, (i, j) ∈ M
    · simp only [pi, dif_pos hj]
      constructor
      · intro h
        have hi := Sum.inl.inj h
        rw [hi]
        exact Classical.choose_spec hj
      · intro h
        exact congrArg Sum.inl (congrArg Prod.fst (hr _ h _ (Classical.choose_spec hj) rfl))
    · simp only [pi, dif_neg hj]
      constructor
      · intro h
        cases h
      · intro h
        exact False.elim (hj ⟨i, h⟩)
  have pinr : Function.Injective (fun j => pi (Sum.inr j)) := by
    intro j k h
    by_cases hj : ∃ i, (i, j) ∈ M
    · obtain ⟨i, hi⟩ := hj
      have hk : (i, k) ∈ M := (cross i k).1 ((cross i j).2 hi |>.trans h)
      exact congrArg Prod.snd (hl _ hi _ hk rfl)
    · by_cases hk : ∃ i, (i, k) ∈ M
      · simp [pi, hj, hk] at h
      · simp only [pi, dif_neg hj, dif_neg hk] at h
        exact congrArg Subtype.val (Sum.inr.inj h)
  let F := (Finset.univ.filter (Proper (q := q) A)).filter (fun c => mof c = M)
  have hc : F.card = Fintype.card (T ↪ Fin q) := by
    symm
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun (e : T ↪ Fin q) _ => fun x => e (pi x))
    · intro e he
      have hm : mof (fun x => e (pi x)) = M := by
        ext p
        rw [mem_mof]
        exact (e.injective.eq_iff).trans (cross p.1 p.2)
      have hp : Proper A (fun x => e (pi x)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j h
          exact Sum.inl.inj (e.injective h)
        · intro i j h
          exact pinr (e.injective h)
        · intro i j h
          exact hA (i, j) ((cross i j).1 (e.injective h))
      simp [F, hp, hm]
    · intro e he f hf h
      apply Function.Embedding.ext
      intro t
      have ht := congrFun h (r t)
      simpa only [hpr] using ht
    · intro c hc
      have hh : Proper A c ∧ mof c = M := by simpa [F] using hc
      have ce : ∀ i j, c (Sum.inl i) = c (Sum.inr j) ↔ (i, j) ∈ M := by
        intro i j
        rw [← mem_mof c (i, j), hh.2]
      have hinj : Function.Injective (fun t => c (r t)) := by
        intro x y h
        cases x with
        | inl i =>
          cases y with
          | inl j => exact congrArg Sum.inl (hh.1.1 h)
          | inr j => exact False.elim (j.property ⟨i, (ce i j.val).1 h⟩)
        | inr i =>
          cases y with
          | inl j => exact False.elim (i.property ⟨j, (ce j i.val).1 h.symm⟩)
          | inr j => exact congrArg Sum.inr (Subtype.ext (hh.1.2.1 h))
      let e : T ↪ Fin q := ⟨fun t => c (r t), hinj⟩
      refine ⟨e, Finset.mem_univ _, ?_⟩
      funext x
      cases x with
      | inl i => rfl
      | inr j =>
        by_cases hj : ∃ i, (i, j) ∈ M
        · change c (r (pi (Sum.inr j))) = c (Sum.inr j)
          simp only [pi, dif_pos hj, r, Sum.elim_inl]
          exact (ce _ j).2 (Classical.choose_spec hj)
        · simp [e, pi, hj, r]
  have himg : (M.image Prod.snd).card = M.card := by
    apply Finset.card_image_of_injOn
    intro e he f hf h
    exact hr e he f hf h
  have hmatched : Fintype.card {j : Fin b // ∃ i, (i, j) ∈ M} = M.card := by
    rw [Fintype.card_subtype]
    have hs : (Finset.univ.filter fun j : Fin b => ∃ i, (i, j) ∈ M) =
        M.image Prod.snd := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨(i, j), hi, rfl⟩
      · rintro ⟨⟨i, k⟩, hi, hk⟩
        change k = j at hk
        subst k
        exact ⟨i, hi⟩
    rw [hs, himg]
  have hu : Fintype.card U = b - M.card := by
    dsimp [U]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hmatched]
  have ht : Fintype.card T = a + b - M.card := by
    change Fintype.card (Fin a ⊕ U) = _
    rw [Fintype.card_sum, Fintype.card_fin, hu]
    have hb := (card_le_of_isMatch M hM).trans (min_le_right a b)
    omega
  change F.card = _
  rw [hc, Fintype.card_embedding_eq, Fintype.card_fin, ht]

open Classical in
theorem sum_regroup {a b : ℕ} (A : Fin a → Fin b → Bool) (q : ℕ) :
    ∑ M ∈ (Finset.univ.powerset.filter fun M : Finset (Fin a × Fin b) =>
        (∀ e ∈ M, A e.1 e.2 = true) ∧ IsMatch M), q.descFactorial (a + b - M.card) =
      ∑ k ∈ Finset.range (min a b + 1), matchingCount A k * q.descFactorial (a + b - k) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (min a b + 1)) ?_]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_const_nat (m := q.descFactorial (a + b - k))
      (fun M hM => by rw [(Finset.mem_filter.1 hM).2])]
    unfold matchingCount
    congr 1
    congr 1
    ext M
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, IsMatch]
    tauto
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_powerset] at hM
    rw [Finset.mem_range]
    have := card_le_of_isMatch M hM.2.2
    omega

theorem part1 {a b : ℕ} (A : Fin a → Fin b → Bool) (q : ℕ) :
    coloringCount A q = ∑ k ∈ Finset.range (min a b + 1),
      matchingCount A k * q.descFactorial (a + b - k) := by
  classical
  rw [← sum_regroup A q]
  unfold coloringCount
  refine (Finset.card_eq_sum_card_fiberwise (f := mof) ?_).trans (Finset.sum_congr rfl ?_)
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
    simp only [Finset.coe_filter, Finset.mem_powerset, Finset.subset_univ, true_and, Set.mem_ofPred_eq]
    exact mof_isMatch A c hc
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_powerset] at hM
    convert fibre_card A M hM.2.2 hM.2.1

theorem matchingCount_eq_permanent {n : ℕ} (A : Fin n → Fin n → Bool) :
    matchingCount A n = permanent A := by
  classical
  let G : Equiv.Perm (Fin n) → Finset (Fin n × Fin n) :=
    fun σ => Finset.univ.image (fun i => (i, σ i))
  have hcard (σ : Equiv.Perm (Fin n)) : (G σ).card = n := by
    dsimp [G]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin n
    · intro i j h
      exact congrArg Prod.fst h
  unfold matchingCount permanent
  symm
  apply Finset.card_bij (fun σ _ => G σ)
  · intro σ hσ
    have hA := (Finset.mem_filter.mp hσ).2
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨hcard σ, ?_, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hA i
    · intro e he f hf hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
      have hij : i ≠ j := by
        intro h
        subst j
        exact hne rfl
      exact ⟨hij, fun h => hij (σ.injective h)⟩
  · intro σ hσ τ hτ heq
    apply Equiv.ext
    intro i
    have hi : (i, σ i) ∈ G τ := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    have hji : j = i := congrArg Prod.fst hj
    subst j
    exact (congrArg Prod.snd hj).symm
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hM
    have hm := hM
    have hfst : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := by
      intro e he f hf hef
      by_contra hne
      exact (hm.2.2 e he f hf hne).1 hef
    have hall : M.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn hfst, hm.1]
      exact (Fintype.card_fin n).symm
    have hex : ∀ i : Fin n, ∃ j : Fin n, (i, j) ∈ M := by
      intro i
      have hi : i ∈ M.image Prod.fst := by
        rw [hall]
        exact Finset.mem_univ _
      obtain ⟨e, he, hei⟩ := Finset.mem_image.mp hi
      refine ⟨e.2, ?_⟩
      rw [← hei]
      exact he
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have he : (i, f i) ≠ (j, f j) := by
        intro h
        exact hne (congrArg Prod.fst h)
      exact (hm.2.2 (i, f i) (hf i) (j, f j) (hf j) he).2 hij
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hinj.bijective_of_finite
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro i
      exact hm.2.1 (i, f i) (hf i)
    · apply Finset.eq_of_subset_of_card_le
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact hf i
      · rw [hcard, hm.1]


theorem part2 {n : ℕ} (A : Fin n → Fin n → Bool) :
    coloringCount A n = n.factorial * permanent A := by
  rw [part1 A n, ← matchingCount_eq_permanent A, min_self, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero]
  · rw [show n + n - n = n by omega, Nat.descFactorial_self]; ring
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), mul_zero]

end P265999

theorem OMA.solution : type_of% @OMA.S_mo_265999.main := by
  exact ⟨fun a b q A => P265999.part1 A q, fun n A => P265999.part2 A⟩
