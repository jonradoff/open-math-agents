import OMAStatements.S_oeis_a160469

namespace OMA.A160469Sol

open OMA.S_oeis_a160469 Finset PowerSeries


/-- Alternating predicate on lists of naturals; flag `true` means the next step must rise. -/
def Alt : Bool → List ℕ → Prop
  | _, [] => True
  | _, [_] => True
  | true, a :: b :: t => a < b ∧ Alt false (b :: t)
  | false, a :: b :: t => b < a ∧ Alt true (b :: t)

/-- Up-down arrangements of a finite set of naturals, as lists. -/
noncomputable def UD (S : Finset ℕ) : Finset (List ℕ) := by
  classical
  exact ((S.sort (· ≤ ·)).permutations.toFinset).filter (fun l => Alt true l)

lemma mem_UD {S : Finset ℕ} {l : List ℕ} :
    l ∈ UD S ↔ l.Nodup ∧ l.toFinset = S ∧ Alt true l := by
  classical
  unfold UD
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, ha⟩
    refine ⟨hp.nodup_iff.mpr (Finset.sort_nodup _ _), ?_, ha⟩
    rw [List.toFinset_eq_of_perm _ _ hp, Finset.sort_toFinset]
  · rintro ⟨hn, hs, ha⟩
    refine ⟨?_, ha⟩
    apply List.perm_of_nodup_nodup_toFinset_eq hn (Finset.sort_nodup _ _)
    rw [hs, Finset.sort_toFinset]

/-- Coefficients of the hyperbolic tangent series `tanh X` from Bernoulli numbers. -/
noncomputable def hc (k : ℕ) : ℚ :=
  if k = 0 then 0 else
    2 ^ (k + 1) * (2 ^ (k + 1) - 1) * bernoulli (k + 1) / ((k + 1).factorial : ℚ)

/-- `tanh X` as a formal power series. -/
noncomputable def Hs : PowerSeries ℚ := PowerSeries.mk hc

/-- `exp (2 X)`. -/
noncomputable def Ps : PowerSeries ℚ := PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ)

/-- Signed, factorial-scaled coefficients: `tz (2m+1)` is the tangent number. -/
noncomputable def tz (k : ℕ) : ℚ := (-1 : ℚ) ^ (k / 2) * (k.factorial : ℚ) * hc k


namespace CA

lemma alt_false_M (M : ℕ) (l2 : List ℕ) (h2 : ∀ x ∈ l2, x < M) :
    Alt false (M :: l2) ↔ Alt true l2 := by
  cases l2 with
  | nil => simp [Alt]
  | cons c t => simp [Alt, h2 c (by simp)]

lemma alt_app (M : ℕ) (l2 : List ℕ) (h2 : ∀ x ∈ l2, x < M) :
    ∀ (l1' : List ℕ) (a : ℕ) (b : Bool), (∀ x ∈ a :: l1', x < M) →
    (Alt b (a :: l1' ++ M :: l2) ↔
      Alt b (a :: l1') ∧ (b = true ↔ Even l1'.length) ∧ Alt true l2) := by
  intro l1'
  induction l1' with
  | nil =>
    intro a b h1
    have ha : a < M := h1 a (by simp)
    cases b with
    | true => simp [Alt, ha, alt_false_M M l2 h2]
    | false =>
      simp only [List.nil_append, List.cons_append, Alt]
      constructor
      · rintro ⟨h, -⟩
        omega
      · rintro ⟨-, h, -⟩
        simp at h
  | cons c t ih =>
    intro a b h1
    have hc : ∀ x ∈ c :: t, x < M := fun x hx => h1 x (List.mem_cons_of_mem a hx)
    have key := ih c (!b) hc
    cases b with
    | true =>
      simp only [List.cons_append, Alt, Bool.not_true] at key ⊢
      rw [key]
      simp only [List.length_cons, Nat.even_add_one]
      constructor
      · rintro ⟨h0, h3, h4, h5⟩
        exact ⟨⟨h0, h3⟩, by simpa using h4, h5⟩
      · rintro ⟨⟨h0, h3⟩, h4, h5⟩
        exact ⟨h0, h3, by simpa using h4, h5⟩
    | false =>
      simp only [List.cons_append, Alt, Bool.not_false] at key ⊢
      rw [key]
      simp only [List.length_cons, Nat.even_add_one]
      constructor
      · rintro ⟨h0, h3, h4, h5⟩
        exact ⟨⟨h0, h3⟩, by simpa using h4, h5⟩
      · rintro ⟨⟨h0, h3⟩, h4, h5⟩
        exact ⟨h0, h3, by simpa using h4, h5⟩

end CA

/-- WORKER CA. -/
lemma alt_split (l1 l2 : List ℕ) (M : ℕ) (h1 : ∀ x ∈ l1, x < M) (h2 : ∀ x ∈ l2, x < M)
    (hne : l1 ≠ [] ∨ l2 ≠ []) :
    Alt true (l1 ++ M :: l2) ↔ Odd l1.length ∧ Alt true l1 ∧ Alt true l2 := by
  cases l1 with
  | nil =>
    cases l2 with
    | nil => simp at hne
    | cons c t =>
      have hc : c < M := h2 c (by simp)
      simp only [List.nil_append, Alt, List.length_nil]
      constructor
      · rintro ⟨h, -⟩
        omega
      · rintro ⟨h, -⟩
        simp at h
  | cons a l1' =>
    rw [CA.alt_app M l2 h2 l1' a true h1, List.length_cons, Nat.odd_add_one,
      Nat.not_odd_iff_even]
    simp only [true_iff]
    tauto

namespace CB

/-- Index form of the alternating predicate, with a general starting flag. -/
lemma alt_iff : ∀ (l : List ℕ) (b : Bool), Alt b l ↔
    ∀ i (h : i + 1 < l.length),
      if (i % 2 = 0 ↔ b = true) then l[i] < l[i + 1] else l[i + 1] < l[i]
  | [], b => by
    cases b <;> simp [Alt]
  | [a], b => by
    cases b <;> simp [Alt]
  | a :: c :: t, b => by
    have ih := alt_iff (c :: t) (!b)
    have key : Alt b (a :: c :: t) ↔
        (if b = true then a < c else c < a) ∧ Alt (!b) (c :: t) := by
      cases b <;> simp [Alt]
    rw [key, ih]
    constructor
    · rintro ⟨h0, H⟩ i hi
      cases i with
      | zero => cases b <;> simpa using h0
      | succ j =>
        have hj : j + 1 < (c :: t).length := by simp at hi ⊢; omega
        have := H j hj
        have hp : ((j + 1) % 2 = 0 ↔ b = true) ↔ (j % 2 = 0 ↔ (!b) = true) := by
          cases b <;> simp <;> omega
        by_cases hc : (j % 2 = 0 ↔ (!b) = true)
        · rw [if_pos hc] at this
          rw [if_pos (hp.mpr hc)]
          simpa using this
        · rw [if_neg hc] at this
          rw [if_neg (fun h => hc (hp.mp h))]
          simpa using this
    · intro H
      refine ⟨?_, fun j hj => ?_⟩
      · have := H 0 (by simp)
        cases b <;> simpa using this
      · have hi : j + 1 + 1 < (a :: c :: t).length := by simp at hj ⊢; omega
        have := H (j + 1) hi
        have hp : ((j + 1) % 2 = 0 ↔ b = true) ↔ (j % 2 = 0 ↔ (!b) = true) := by
          cases b <;> simp <;> omega
        by_cases hc : (j % 2 = 0 ↔ (!b) = true)
        · rw [if_pos (hp.mpr hc)] at this
          rw [if_pos hc]
          simpa using this
        · rw [if_neg (fun h => hc (hp.mp h))] at this
          rw [if_neg hc]
          simpa using this

/-- The list of values of a permutation. -/
def L {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn (fun i => (σ i : ℕ))

lemma alt_L {n : ℕ} (σ : Equiv.Perm (Fin n)) : Alt true (L σ) ↔ IsUpDown σ := by
  rw [alt_iff]
  simp only [L, List.length_ofFn, List.getElem_ofFn, iff_true]
  constructor
  · intro H i j hij
    have hlt : i.val + 1 < n := by have := j.isLt; omega
    have := H i.val hlt
    have hj : j = ⟨i.val + 1, hlt⟩ := Fin.ext hij
    subst hj
    simpa using this
  · intro H i hi
    exact H ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl

lemma L_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : IsUpDown σ) :
    L σ ∈ UD (Finset.range n) := by
  rw [mem_UD]
  refine ⟨?_, ?_, (alt_L σ).mpr h⟩
  · rw [L, List.nodup_ofFn]
    intro a b hab
    exact σ.injective (Fin.ext hab)
  · ext x
    simp only [L, List.mem_toFinset, List.mem_ofFn, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact (σ i).isLt
    · intro hx
      exact ⟨σ.symm ⟨x, hx⟩, by simp⟩

lemma L_inj {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (h : L σ = L τ) : σ = τ := by
  have := List.ofFn_injective h
  exact Equiv.ext fun i => Fin.ext (congrFun this i)

lemma L_surj {n : ℕ} (l : List ℕ) (hl : l ∈ UD (Finset.range n)) :
    ∃ σ : Equiv.Perm (Fin n), IsUpDown σ ∧ L σ = l := by
  rw [mem_UD] at hl
  obtain ⟨hn, hs, ha⟩ := hl
  have hlen : l.length = n := by
    rw [← List.toFinset_card_of_nodup hn, hs, Finset.card_range]
  have hmem : ∀ i (hi : i < l.length), l[i] < n := by
    intro i hi
    have h1 : l[i] ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
    rw [hs, Finset.mem_range] at h1
    exact h1
  let f : Fin n → Fin n := fun i => ⟨l[i.val]'(by omega), hmem _ _⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h2 : l[i.val]'(by omega) = l[j.val]'(by omega) := congrArg Fin.val hij
    exact Fin.ext ((hn.getElem_inj_iff).mp h2)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hL : L σ = l := by
    apply List.ext_getElem
    · simp [L, hlen]
    · intro i h1 h2
      simp [L, σ, f]
  exact ⟨σ, (alt_L σ).mp (hL ▸ ha), hL⟩

end CB

/-- WORKER CB. -/
lemma zig_eq_card (n : ℕ) : eulerZigzag n = (UD (Finset.range n)).card := by
  classical
  unfold eulerZigzag
  apply Finset.card_bij (fun σ _ => CB.L σ)
  · intro σ hσ
    exact CB.L_mem σ (Finset.mem_filter.mp hσ).2
  · intro σ _ τ _ h
    exact CB.L_inj σ τ h
  · intro l hl
    obtain ⟨σ, hσ, hL⟩ := CB.L_surj l hl
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, hL⟩

namespace CC

/-- The split of a list at the first occurrence of `M` is unique. -/
lemma split_unique (M : ℕ) : ∀ (l1 l1' l2 l2' : List ℕ), M ∉ l1 → M ∉ l1' →
    l1 ++ M :: l2 = l1' ++ M :: l2' → l1 = l1' ∧ l2 = l2'
  | [], [], l2, l2', _, _, h => by simpa using h
  | [], b :: t, l2, l2', _, h', h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at h'
  | a :: t, [], l2, l2', h0, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at h0
  | a :: t, b :: t', l2, l2', h0, h', h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := split_unique M t t' l2 l2' (fun hm => h0 (List.mem_cons_of_mem _ hm))
        (fun hm => h' (List.mem_cons_of_mem _ hm)) h
      exact ⟨by rw [this.1], this.2⟩

end CC

/-- WORKER CC. -/
lemma card_UD_split (S : Finset ℕ) (M : ℕ) (hM : M ∈ S) (hMax : ∀ x ∈ S, x ≤ M)
    (hS : 2 ≤ S.card) :
    (UD S).card = ∑ A ∈ (S.erase M).powerset with Odd A.card,
      (UD A).card * (UD ((S.erase M) \ A)).card := by
  classical
  have notin : ∀ A ∈ (S.erase M).powerset.filter (fun A => Odd A.card), ∀ l ∈ UD A, M ∉ l := by
    intro A hA l hl hMl
    have hA' := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have : M ∈ A := by rw [← (mem_UD.mp hl).2.1]; exact List.mem_toFinset.mpr hMl
    exact Finset.notMem_erase M S (hA' this)
  have key : UD S = ((S.erase M).powerset.filter (fun A => Odd A.card)).biUnion
      (fun A => (UD A ×ˢ UD ((S.erase M) \ A)).image (fun p => p.1 ++ M :: p.2)) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
      Finset.mem_product, Prod.exists]
    constructor
    · intro hl
      obtain ⟨hnd, hset, halt⟩ := mem_UD.mp hl
      have hMl : M ∈ l := by rw [← List.mem_toFinset, hset]; exact hM
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hMl
      have hmemS : ∀ x, x ∈ l1 ++ M :: l2 ↔ x ∈ S := fun x => by rw [← List.mem_toFinset, hset]
      rw [List.nodup_append, List.nodup_cons] at hnd
      obtain ⟨hn1, ⟨hM2, hn2⟩, hdis⟩ := hnd
      have hM1 : M ∉ l1 := fun h => hdis M h M List.mem_cons_self rfl
      have h1 : ∀ x ∈ l1, x < M := fun x hx =>
        lt_of_le_of_ne (hMax x ((hmemS x).mp (List.mem_append_left _ hx)))
          (fun h => hM1 (h ▸ hx))
      have h2 : ∀ x ∈ l2, x < M := fun x hx =>
        lt_of_le_of_ne (hMax x ((hmemS x).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hx))))
          (fun h => hM2 (h ▸ hx))
      have hne : l1 ≠ [] ∨ l2 ≠ [] := by
        by_contra hc
        push Not at hc
        obtain ⟨rfl, rfl⟩ := hc
        have : S = {M} := by rw [← hset]; simp
        rw [this] at hS
        simp at hS
      obtain ⟨hodd, ha1, ha2⟩ := (alt_split l1 l2 M h1 h2 hne).mp halt
      refine ⟨l1.toFinset, ⟨?_, ?_⟩, l1, l2, ⟨?_, ?_⟩, rfl⟩
      · intro x hx
        rw [List.mem_toFinset] at hx
        rw [Finset.mem_erase]
        exact ⟨fun h => hM1 (h ▸ hx), (hmemS x).mp (List.mem_append_left _ hx)⟩
      · rw [List.toFinset_card_of_nodup hn1]; exact hodd
      · exact mem_UD.mpr ⟨hn1, rfl, ha1⟩
      · refine mem_UD.mpr ⟨hn2, ?_, ha2⟩
        ext x
        simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · intro hx
          exact ⟨⟨fun h => hM2 (h ▸ hx),
            (hmemS x).mp (List.mem_append_right _ (List.mem_cons_of_mem _ hx))⟩,
            fun h => hdis x h x (List.mem_cons_of_mem _ hx) rfl⟩
        · rintro ⟨⟨hxM, hxS⟩, hx1⟩
          have := (hmemS x).mpr hxS
          simp only [List.mem_append, List.mem_cons] at this
          rcases this with h | h | h
          · exact absurd h hx1
          · exact absurd h hxM
          · exact h
    · rintro ⟨A, ⟨hAT, hodd⟩, l1, l2, ⟨hl1, hl2⟩, rfl⟩
      obtain ⟨hn1, hs1, ha1⟩ := mem_UD.mp hl1
      obtain ⟨hn2, hs2, ha2⟩ := mem_UD.mp hl2
      have hm1 : ∀ x, x ∈ l1 ↔ x ∈ A := fun x => by rw [← List.mem_toFinset, hs1]
      have hm2 : ∀ x, x ∈ l2 ↔ x ∈ (S.erase M) \ A := fun x => by rw [← List.mem_toFinset, hs2]
      have h1 : ∀ x ∈ l1, x < M := by
        intro x hx
        have := Finset.mem_erase.mp (hAT ((hm1 x).mp hx))
        exact lt_of_le_of_ne (hMax x this.2) this.1
      have h2 : ∀ x ∈ l2, x < M := by
        intro x hx
        have := Finset.mem_erase.mp (Finset.mem_sdiff.mp ((hm2 x).mp hx)).1
        exact lt_of_le_of_ne (hMax x this.2) this.1
      have hlen : l1.length = A.card := by rw [← hs1, List.toFinset_card_of_nodup hn1]
      have hne : l1 ≠ [] ∨ l2 ≠ [] := by
        left
        rintro rfl
        rw [← hlen] at hodd
        exact absurd hodd (by decide)
      refine mem_UD.mpr ⟨?_, ?_, (alt_split l1 l2 M h1 h2 hne).mpr ⟨hlen ▸ hodd, ha1, ha2⟩⟩
      · rw [List.nodup_append, List.nodup_cons]
        refine ⟨hn1, ⟨fun h => (lt_irrefl M) (h2 M h), hn2⟩, ?_⟩
        intro a ha b hb hab
        subst hab
        rcases List.mem_cons.mp hb with h | h
        · exact (lt_irrefl a) (h ▸ h1 a ha)
        · exact (Finset.mem_sdiff.mp ((hm2 a).mp h)).2 ((hm1 a).mp ha)
      · ext x
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, hm1, hm2,
          Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro (h | rfl | ⟨⟨_, h⟩, _⟩)
          · exact (Finset.mem_erase.mp (hAT h)).2
          · exact hM
          · exact h
        · intro hx
          by_cases hxM : x = M
          · exact Or.inr (Or.inl hxM)
          · by_cases hxA : x ∈ A
            · exact Or.inl hxA
            · exact Or.inr (Or.inr ⟨⟨hxM, hx⟩, hxA⟩)
  rw [key, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro A hA
    rw [Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨a1, a2⟩ hp ⟨b1, b2⟩ hq h
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := CC.split_unique M a1 b1 a2 b2 (notin A hA a1 hp.1) (notin A hA b1 hq.1) h
    rfl
  · intro A hA B hB hAB
    rw [Finset.mem_coe] at hA hB
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hlA hlB
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at hlA hlB
    obtain ⟨a1, a2, ⟨ha1, ha2⟩, rfl⟩ := hlA
    obtain ⟨b1, b2, ⟨hb1, hb2⟩, hb⟩ := hlB
    have := CC.split_unique M b1 a1 b2 a2 (notin B hB b1 hb1) (notin A hA a1 ha1) hb
    apply hAB
    rw [← (mem_UD.mp ha1).2.1, ← (mem_UD.mp hb1).2.1, this.1]

namespace CD

lemma UD_empty : UD (∅ : Finset ℕ) = {[]} := by
  ext l
  rw [mem_UD, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h, -⟩
    exact (List.toFinset_eq_empty_iff l).mp h
  · rintro rfl
    exact ⟨List.nodup_nil, rfl, trivial⟩

lemma UD_single (x : ℕ) : UD ({x} : Finset ℕ) = {[x]} := by
  ext l
  rw [mem_UD, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, h, -⟩
    have hl : l.length = 1 := by
      rw [← List.toFinset_card_of_nodup hn, h, Finset.card_singleton]
    match l, hl with
    | [y], _ =>
      have hy : y = x := by simpa using h
      rw [hy]
  · rintro rfl
    exact ⟨List.nodup_singleton x, by simp, trivial⟩

lemma card_le_one (S : Finset ℕ) (hS : S.card ≤ 1) : (UD S).card = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h | h
  · rw [Finset.card_eq_zero.mp h, UD_empty, Finset.card_singleton]
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    rw [UD_single, Finset.card_singleton]

lemma step (S : Finset ℕ) (N : ℕ) (hN : S.card = N) (h2 : 2 ≤ N)
    (IH : ∀ m < N, ∀ T : Finset ℕ, T.card = m → (UD T).card = (UD (Finset.range m)).card) :
    (UD S).card = ∑ k ∈ Finset.range (N - 1 + 1),
      if Odd k then (N - 1).choose k * (UD (Finset.range k)).card *
        (UD (Finset.range (N - 1 - k))).card
      else 0 := by
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hM : S.max' hne ∈ S := Finset.max'_mem S hne
  have hMax : ∀ x ∈ S, x ≤ S.max' hne := fun x hx => Finset.le_max' S x hx
  have hE : (S.erase (S.max' hne)).card = N - 1 := by
    rw [Finset.card_erase_of_mem hM, hN]
  rw [card_UD_split S (S.max' hne) hM hMax (by omega)]
  have key : ∀ A ∈ (S.erase (S.max' hne)).powerset.filter (fun A => Odd A.card),
      (UD A).card * (UD ((S.erase (S.max' hne)) \ A)).card =
      (UD (Finset.range A.card)).card * (UD (Finset.range (N - 1 - A.card))).card := by
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    have hAc : A.card ≤ N - 1 := hE ▸ Finset.card_le_card hA.1
    rw [IH A.card (by omega) A rfl]
    rw [IH (N - 1 - A.card) (by omega) ((S.erase (S.max' hne)) \ A)
      (by rw [Finset.card_sdiff_of_subset hA.1, hE])]
  rw [Finset.sum_congr rfl key, Finset.sum_filter, Finset.sum_powerset]
  rw [← hE]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_powersetCard j (S.erase (S.max' hne))
    (fun m => if Odd m then (UD (Finset.range m)).card *
      (UD (Finset.range ((S.erase (S.max' hne)).card - m))).card else 0), smul_eq_mul]
  split_ifs <;> ring

lemma inv : ∀ N : ℕ, ∀ S : Finset ℕ, S.card = N → (UD S).card = (UD (Finset.range N)).card := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro S hS
    rcases Nat.lt_or_ge N 2 with h | h
    · rw [card_le_one S (by omega), card_le_one _ (by rw [Finset.card_range]; omega)]
    · rw [step S N hS h IH, step (Finset.range N) N (Finset.card_range N) h IH]

end CD

/-- WORKER CD. -/
lemma card_UD_rec (n : ℕ) (hn : 1 ≤ n) :
    (UD (Finset.range (n + 1))).card = ∑ k ∈ Finset.range (n + 1),
      if Odd k then n.choose k * (UD (Finset.range k)).card * (UD (Finset.range (n - k))).card
      else 0 := by
  have h := CD.step (Finset.range (n + 1)) (n + 1) (Finset.card_range _) (by omega)
    (fun m _ T hT => CD.inv m T hT)
  have e : n + 1 - 1 = n := by omega
  rw [e] at h
  exact h

/-- WORKER CD. -/
lemma card_UD_one : (UD (Finset.range 1)).card = 1 :=
  CD.card_le_one _ (by rw [Finset.card_range])

theorem zig_one : eulerZigzag 1 = 1 := by
  rw [zig_eq_card, card_UD_one]

theorem zig_rec (n : ℕ) (hn : 1 ≤ n) :
    eulerZigzag (n + 1) = ∑ k ∈ Finset.range (n + 1),
      if Odd k then n.choose k * eulerZigzag k * eulerZigzag (n - k) else 0 := by
  simp only [zig_eq_card]
  exact card_UD_rec n hn


namespace A12

lemma ps_sq : Ps ^ 2 = PowerSeries.rescale (4 : ℚ) (PowerSeries.exp ℚ) := by
  unfold Ps
  rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
  norm_num

lemma x_hs : X * Hs = PowerSeries.rescale (4 : ℚ) (bernoulliPowerSeries ℚ) -
    PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) + X := by
  ext n
  rcases n with _ | n
  · simp only [map_add, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_X, bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply]
    norm_num
  · rw [PowerSeries.coeff_succ_X_mul]
    rcases n with _ | n
    · simp [Hs, hc, bernoulliPowerSeries, bernoulli_one]
      norm_num
    · simp only [Hs, hc, bernoulliPowerSeries, map_add, map_sub, PowerSeries.coeff_rescale,
        PowerSeries.coeff_mk, PowerSeries.coeff_X, Algebra.algebraMap_self, RingHom.id_apply]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      rw [if_neg (by omega)]
      rw [show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
      ring

lemma ps_sub_one_ne : Ps - 1 ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 1) h
  simp [Ps, PowerSeries.coeff_exp] at this

lemma ps_add_one_ne : Ps + 1 ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 0) h
  simp only [Ps, map_add, map_zero, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_one, Algebra.algebraMap_self, RingHom.id_apply] at this
  norm_num at this

lemma d_ps : d⁄dX ℚ Ps = 2 * Ps := by
  ext n
  rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative]
  simp only [Ps, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, Nat.factorial_succ]
  push_cast
  field_simp
  ring

end A12

/-- WORKER A1. -/
lemma Hs_eq : (Ps + 1) * Hs = Ps - 1 := by
  have hb := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h2 := congrArg (PowerSeries.rescale (2 : ℚ)) hb
  have h4 := congrArg (PowerSeries.rescale (4 : ℚ)) hb
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at h2 h4
  rw [← A12.ps_sq] at h4
  change PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) * (Ps - 1) = _ at h2
  rw [show (PowerSeries.C (2 : ℚ)) = (2 : PowerSeries ℚ) from map_ofNat PowerSeries.C 2] at h2
  rw [show (PowerSeries.C (4 : ℚ)) = (4 : PowerSeries ℚ) from map_ofNat PowerSeries.C 4] at h4
  have hx := A12.x_hs
  have hne : (X : PowerSeries ℚ) * (Ps - 1) ≠ 0 :=
    mul_ne_zero PowerSeries.X_ne_zero A12.ps_sub_one_ne
  apply mul_left_cancel₀ hne
  linear_combination (Ps ^ 2 - 1) * hx + h4 - (Ps + 1) * h2

/-- WORKER A2. -/
lemma Hs_deriv : d⁄dX ℚ Hs = 1 - Hs ^ 2 := by
  have hd := congrArg (d⁄dX ℚ) Hs_eq
  rw [Derivation.leibniz, map_add, map_sub, Derivation.map_one_eq_zero, A12.d_ps,
    smul_eq_mul, smul_eq_mul] at hd
  apply mul_left_cancel₀ A12.ps_add_one_ne
  linear_combination hd + (Hs - 1) * Hs_eq

namespace A3

lemma hc_even (k : ℕ) (hk : Even k) : hc k = 0 := by
  unfold hc
  split_ifs with h
  · rfl
  · rw [bernoulli_eq_zero_of_odd hk.add_one (by omega)]
    simp

lemma coeff_rel (n : ℕ) (hn : 1 ≤ n) :
    hc (n + 1) * (n + 1) = - ∑ k ∈ Finset.range (n + 1), hc k * hc (n - k) := by
  have h := congrArg (coeff n) Hs_deriv
  rw [coeff_derivative, map_sub, coeff_one, pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Hs, coeff_mk, if_neg (show n ≠ 0 by omega), zero_sub] at h
  exact h

lemma sign_split (m j : ℕ) (hj : 2 * j + 1 ≤ m + m) :
    ((-1 : ℚ) ^ ((2 * j + 1) / 2)) * (-1) ^ ((m + m - (2 * j + 1)) / 2) = - (-1) ^ m := by
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (m + m - (2 * j + 1)) / 2 = m - j - 1 := by omega
  have h3 : m = (j + (m - j - 1)) + 1 := by omega
  rw [h1, h2, ← pow_add]
  conv_rhs => rw [h3]
  rw [pow_succ]
  ring

end A3

/-- WORKER A3. -/
lemma tz_one : tz 1 = 1 := by
  norm_num [tz, hc, bernoulli_two, Nat.factorial]

/-- WORKER A3. -/
lemma tz_rec (n : ℕ) (hn : Even n) (hn1 : 1 ≤ n) :
    tz (n + 1) = ∑ k ∈ Finset.range (n + 1),
      if Odd k then (n.choose k : ℚ) * tz k * tz (n - k) else 0 := by
  obtain ⟨m, rfl⟩ := hn
  have hm : (m + m + 1) / 2 = m := by omega
  have hrel := A3.coeff_rel (m + m) hn1
  have hL : tz (m + m + 1) = (-1 : ℚ) ^ m * ((m + m).factorial : ℚ) *
      (hc (m + m + 1) * (((m + m : ℕ) : ℚ) + 1)) := by
    unfold tz
    rw [hm, Nat.factorial_succ]
    push_cast
    ring
  rw [hL, hrel, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  split_ifs with hodd
  · obtain ⟨j, rfl⟩ := hodd
    have hfac : ((m + m).choose (2 * j + 1) : ℚ) * ((2 * j + 1).factorial : ℚ) *
        ((m + m - (2 * j + 1)).factorial : ℚ) = ((m + m).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
    have hs := A3.sign_split m j (by omega)
    unfold tz
    linear_combination
      (-(((m + m).choose (2 * j + 1) : ℚ) * ((2 * j + 1).factorial : ℚ) *
        ((m + m - (2 * j + 1)).factorial : ℚ) * hc (2 * j + 1) * hc (m + m - (2 * j + 1)))) * hs +
      ((-1 : ℚ) ^ m * hc (2 * j + 1) * hc (m + m - (2 * j + 1))) * hfac
  · rw [A3.hc_even k (Nat.not_odd_iff_even.mp hodd)]
    simp


theorem andre : ∀ k, Odd k → (eulerZigzag k : ℚ) = tz k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by obtain ⟨j, hj⟩ := hk; omega⟩
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      rw [zig_one, tz_one]
      norm_num
    · have hn : Even n := by
        rcases Nat.even_or_odd n with h | h
        · exact h
        · exfalso
          obtain ⟨a, ha⟩ := h
          obtain ⟨b, hb⟩ := hk
          omega
      rw [zig_rec n hpos, tz_rec n hn hpos]
      push_cast
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      split_ifs with hodd
      · have h2 : Odd (n - j) := by
          obtain ⟨a, ha⟩ := hn
          obtain ⟨b, hb⟩ := hodd
          exact ⟨a - b - 1, by omega⟩
        rw [IH j (by omega) hodd, IH (n - j) (by omega) h2]
      · rfl


namespace N1

lemma odd_ne_zero {x : ℤ} (hx : Odd x) : x ≠ 0 := by
  intro h
  obtain ⟨d, hd⟩ := hx
  omega

lemma sum_inv_odd (s : Finset ℕ) (hs : ∀ p ∈ s, Odd p) :
    ∃ r q : ℤ, Odd q ∧ ∑ p ∈ s, (1 : ℚ) / p = (r : ℚ) / q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, odd_one, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, q, hq, hrq⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    have hao : Odd a := hs a (Finset.mem_insert_self a s)
    have haz : Odd (a : ℤ) := (Int.odd_coe_nat a).mpr hao
    have ha0 : (a : ℚ) ≠ 0 := by
      have : (a : ℤ) ≠ 0 := odd_ne_zero haz
      exact_mod_cast this
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast odd_ne_zero hq
    refine ⟨q + a * r, a * q, haz.mul hq, ?_⟩
    rw [Finset.sum_insert ha, hrq]
    push_cast
    field_simp

lemma key (B : ℚ) (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime) (z : ℤ)
    (hz : (z : ℚ) = B + ∑ p ∈ S, (1 : ℚ) / p) :
    ∃ β δ : ℤ, Odd β ∧ Odd δ ∧ B = (β : ℚ) / (2 * δ) := by
  have hodd : ∀ p ∈ S.erase 2, Odd p := by
    intro p hp
    rw [Finset.mem_erase] at hp
    exact (hS p hp.2).eq_two_or_odd'.resolve_left hp.1
  obtain ⟨r, q, hq, hrq⟩ := sum_inv_odd _ hodd
  rw [← Finset.add_sum_erase S _ h2, hrq] at hz
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast odd_ne_zero hq
  refine ⟨2 * z * q - q - 2 * r, q, ?_, hq, ?_⟩
  · have e : 2 * z * q - q - 2 * r = 2 * (z * q - r - q) + q := by ring
    rw [e]
    exact Even.add_odd (even_two_mul _) hq
  · have hb : B = z - (1 / 2 + r / q) := by
      rw [hz]
      push_cast
      ring
    rw [hb]
    push_cast
    field_simp
    ring

lemma vodd {x : ℤ} (hx : Odd x) : padicValInt 2 x = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro h
  have h' : (2 : ℤ) ∣ x := by exact_mod_cast h
  obtain ⟨c, hc⟩ := h'
  obtain ⟨d, hd⟩ := hx
  omega

lemma vpow (k : ℕ) : padicValInt 2 ((2 : ℤ) ^ k) = k := by
  have e : (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
  rw [e, padicValInt.of_nat, padicValNat.prime_pow]

lemma s_odd (m : ℕ) : (Nat.digits 2 (2 * m + 1)).sum = 1 + (Nat.digits 2 m).sum := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2, List.sum_cons]

lemma s_even (m : ℕ) : (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  rw [h1, h2, List.sum_cons, zero_add]

lemma s_pos (k : ℕ) (hk : k ≠ 0) : 1 ≤ (Nat.digits 2 k).sum := by
  have h := Nat.getLast_digit_ne_zero 2 hk
  have hmem := List.getLast_mem ((Nat.digits_ne_nil_iff_ne_zero (b := 2)).mpr hk)
  have := List.le_sum_of_mem hmem
  omega

lemma leg (k : ℕ) : padicValNat 2 k.factorial = k - (Nat.digits 2 k).sum := by
  have := sub_one_mul_padicValNat_factorial (p := 2) k
  simpa using this

end N1

/-- WORKER NV. von Staudt–Clausen gives `B_{2n} = odd / (2 * odd)`. -/
lemma bern_two_adic (n : ℕ) (hn : 1 ≤ n) :
    ∃ β δ : ℤ, Odd β ∧ Odd δ ∧ bernoulli (2 * n) = (β : ℚ) / (2 * δ) := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen n
  refine N1.key _ _ ?_ ?_ z hz
  · simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two, by simp⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1

/-- WORKER NV. -/
lemma val_T (n : ℕ) (hn : 1 ≤ n) (T : ℕ)
    (hT : (T : ℚ) = (-1) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n)) :
    T ≠ 0 ∧ padicValNat 2 T + padicValNat 2 n = 2 * n - 2 := by
  obtain ⟨β, δ, hβ, hδ, hB⟩ := bern_two_adic n hn
  have hδ0 : δ ≠ 0 := N1.odd_ne_zero hδ
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hδq : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ0
  have hOodd : Odd ((-1 : ℤ) ^ (n - 1) * (2 ^ (2 * n) - 1) * β) := by
    refine (Odd.mul (Odd.pow (Odd.neg odd_one)) ?_).mul hβ
    exact Even.sub_odd ((Int.even_pow).mpr ⟨even_two, by omega⟩) odd_one
  have hO0 := N1.odd_ne_zero hOodd
  have hq : (((T : ℤ) * n * δ * 2 ^ 2 : ℤ) : ℚ) =
      (((2 : ℤ) ^ (2 * n) * ((-1 : ℤ) ^ (n - 1) * (2 ^ (2 * n) - 1) * β) : ℤ) : ℚ) := by
    push_cast
    rw [hT, hB]
    field_simp
    ring
  have hz : (T : ℤ) * n * δ * 2 ^ 2 =
      (2 : ℤ) ^ (2 * n) * ((-1 : ℤ) ^ (n - 1) * (2 ^ (2 * n) - 1) * β) := by
    exact_mod_cast hq
  have hT0 : T ≠ 0 := by
    rintro rfl
    have h0 : (2 : ℤ) ^ (2 * n) * ((-1 : ℤ) ^ (n - 1) * (2 ^ (2 * n) - 1) * β) = 0 := by
      rw [← hz]
      simp
    rcases mul_eq_zero.mp h0 with h | h
    · exact pow_ne_zero _ two_ne_zero h
    · exact hO0 h
  refine ⟨hT0, ?_⟩
  have hTz : (T : ℤ) ≠ 0 := by exact_mod_cast hT0
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hv := congrArg (padicValInt 2) hz
  rw [padicValInt.mul (mul_ne_zero (mul_ne_zero hTz hnz) hδ0) (pow_ne_zero _ two_ne_zero),
    padicValInt.mul (mul_ne_zero hTz hnz) hδ0, padicValInt.mul hTz hnz,
    padicValInt.mul (pow_ne_zero _ two_ne_zero) hO0, padicValInt.of_nat, padicValInt.of_nat,
    N1.vodd hδ, N1.vodd hOodd, N1.vpow, N1.vpow] at hv
  omega

/-- WORKER NL. Legendre's formula, in the shape used below. -/
lemma val_fact (n : ℕ) (hn : 1 ≤ n) :
    padicValNat 2 ((2 * n - 1).factorial) = 2 * (n - 1) - binaryDigitSum (2 * (n - 1)) ∧
    padicValNat 2 ((2 * n - 1).factorial) + padicValNat 2 n ≤ 2 * n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have e2 : m + 1 - 1 = m := by omega
  rw [e1, e2]
  unfold binaryDigitSum
  have hL := N1.leg (2 * m + 1)
  rw [N1.s_odd] at hL
  rw [N1.s_even]
  have hle := Nat.digit_sum_le 2 m
  refine ⟨by omega, ?_⟩
  have hA := N1.leg (m + 1)
  have hB := N1.leg m
  have hmul : padicValNat 2 (m + 1).factorial =
      padicValNat 2 (m + 1) + padicValNat 2 m.factorial := by
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero m)]
  have hpos := N1.s_pos (m + 1) (by omega)
  have hle2 := Nat.digit_sum_le 2 (m + 1)
  omega

namespace NN

lemma pv (k m : ℕ) (hm : Odd m) : padicValNat 2 (2 ^ k * m) = k := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hm
    omega
  have hnd : ¬ 2 ∣ m := by
    rintro ⟨s, hs⟩
    obtain ⟨r, hr⟩ := hm
    omega
  rw [padicValNat.mul (by positivity) hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd]
  simp

lemma num_eq (x : ℚ) (p q : ℕ) (hq : 0 < q) (hc : Nat.Coprime p q) (hx : x * q = p) :
    (x.num : ℚ) = p := by
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hxe : x = ((p : ℤ) : ℚ) / ((q : ℤ) : ℚ) := by
    rw [Int.cast_natCast, Int.cast_natCast, eq_div_iff hq']
    exact hx
  rw [hxe, Rat.num_div_eq_of_coprime (by exact_mod_cast hq) (by simpa using hc)]
  simp

end NN

/-- WORKER NN. -/
lemma num_combo (T D n : ℕ) (hT : 0 < T) (hD : 0 < D) (hn : 1 ≤ n)
    (hca : padicValNat 2 D ≤ padicValNat 2 T) (ha : padicValNat 2 T ≤ 2 * n - 1) :
    (((T : ℚ) / D).num : ℚ) * (((T : ℚ) / 2 ^ (2 * n - 1)).num : ℚ) /
      (((T : ℚ) / (4 ^ n * D)).num : ℚ) = (T : ℚ) / 2 ^ (padicValNat 2 D) := by
  obtain ⟨a, u, hu, hTe⟩ := Nat.exists_eq_two_pow_mul_odd hT.ne'
  obtain ⟨c, w, hw, hDe⟩ := Nat.exists_eq_two_pow_mul_odd hD.ne'
  have hva : padicValNat 2 T = a := by rw [hTe]; exact NN.pv a u hu
  have hvc : padicValNat 2 D = c := by rw [hDe]; exact NN.pv c w hw
  rw [hva, hvc] at hca
  rw [hva] at ha
  rw [hvc]
  obtain ⟨g, u', w', hg, hcop, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left w hu.pos)
  have hu' : Odd u' := hu.of_dvd_nat (Dvd.intro g rfl)
  have hw' : Odd w' := hw.of_dvd_nat (Dvd.intro g rfl)
  have hTq : (T : ℚ) = 2 ^ a * u' * g := by rw [hTe]; push_cast; ring
  have hDq : (D : ℚ) = 2 ^ c * w' * g := by rw [hDe]; push_cast; ring
  have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hu0 : (u' : ℚ) ≠ 0 := by exact_mod_cast hu'.pos.ne'
  have hw0 : (w' : ℚ) ≠ 0 := by exact_mod_cast hw'.pos.ne'
  have e1 : (2 : ℚ) ^ a = 2 ^ (a - c) * 2 ^ c := by rw [← pow_add]; congr 1; omega
  have e2 : (2 : ℚ) ^ (2 * n - 1) = 2 ^ (2 * n - 1 - a) * 2 ^ a := by
    rw [← pow_add]; congr 1; omega
  have e3 : (4 : ℚ) ^ n * 2 ^ c = 2 ^ (2 * n + c - a) * 2 ^ a := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have h1 : (((T : ℚ) / D).num : ℚ) = ((2 ^ (a - c) * u' : ℕ) : ℚ) := by
    apply NN.num_eq _ _ w' hw'.pos
    · exact Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hw')) hcop
    · rw [hTq, hDq, e1]; push_cast; field_simp
  have h2 : (((T : ℚ) / 2 ^ (2 * n - 1)).num : ℚ) = ((u' * g : ℕ) : ℚ) := by
    apply NN.num_eq _ _ (2 ^ (2 * n - 1 - a)) (by positivity)
    · exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hu)
    · rw [hTq, e2]; push_cast; field_simp
  have h3 : (((T : ℚ) / (4 ^ n * D)).num : ℚ) = ((u' : ℕ) : ℚ) := by
    apply NN.num_eq _ _ (w' * 2 ^ (2 * n + c - a)) (Nat.mul_pos hw'.pos (by positivity))
    · exact Nat.Coprime.mul_right hcop (Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hu'))
    · rw [hTq, hDq, show (4 : ℚ) ^ n * (2 ^ c * w' * g) = (4 ^ n * 2 ^ c) * w' * g by ring, e3]
      push_cast
      field_simp
  rw [h1, h2, h3, hTq, e1]
  push_cast
  field_simp

/-- WORKER NN. -/
lemma tz_odd (n : ℕ) (hn : 1 ≤ n) :
    tz (2 * n - 1) = (-1) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  have h3 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
  have hf : ((2 * (m + 1)).factorial : ℚ) = (2 * ((m + 1 : ℕ) : ℚ)) * ((2 * m + 1).factorial : ℚ) := by
    rw [← h3, Nat.factorial_succ]
    push_cast
    ring
  rw [h1, tz, hc, if_neg (by omega), h2, h3, Nat.add_sub_cancel, hf]
  have hm : (2 * ((m + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  have hfac : ((2 * m + 1).factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-- WORKER NN. -/
theorem main_of_andre (h : ∀ k, Odd k → (eulerZigzag k : ℚ) = tz k) :
    ∀ n : ℕ, 1 ≤ n →
      leftColumn n = (tangentNumerator n : ℚ) * bernoulliNumeratorRatio (n - 1) := by
  intro n hn
  set T := eulerZigzag (2 * n - 1) with hTdef
  have hT : (T : ℚ) = (-1) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) /
      (2 * n) :=
    (h _ ⟨n - 1, by omega⟩).trans (tz_odd n hn)
  obtain ⟨hT0, hvT⟩ := val_T n hn T hT
  obtain ⟨hf1, hf2⟩ := val_fact n hn
  set D := (2 * n - 1).factorial with hDdef
  have hDpos : 0 < D := Nat.factorial_pos _
  have hcombo := num_combo T D n (Nat.pos_of_ne_zero hT0) hDpos hn (by omega) (by omega)
  have hL : leftColumn n = (T : ℚ) / 2 ^ (padicValNat 2 D) := by
    rw [hf1]
    show (eulerZigzag (2 * (n - 1) + 1) : ℚ) /
      (2 : ℚ) ^ (2 * (n - 1) - binaryDigitSum (2 * (n - 1))) = _
    rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  have hfacQ : ((2 * n).factorial : ℚ) = 2 * n * D := by
    rw [hDdef, ← Nat.mul_factorial_pred (show 2 * n ≠ 0 by omega)]
    push_cast
    ring
  rw [hL]
  simp only [tangentNumerator, bernoulliNumeratorRatio, Nat.sub_add_cancel hn]
  rw [← hcombo, mul_div_assoc]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have e4 : (4 : ℚ) ^ n = 2 * 2 ^ (2 * n - 1) := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega, pow_mul]
    norm_num
  have e5 : (2 : ℚ) ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]
    norm_num
  rw [e5] at hT
  generalize hε : (-1 : ℚ) ^ (n - 1) = ε at hT ⊢
  have hε' : ε = 1 ∨ ε = -1 := hε ▸ neg_one_pow_eq_or ℚ (n - 1)
  have hb : (4 ^ n - 1) * bernoulli (2 * n) = ε * ((T : ℚ) * (2 * n) / 4 ^ n) := by
    rcases hε' with rfl | rfl <;> (rw [hT]; field_simp)
  have hA : ε * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) /
      ((2 * n).factorial : ℚ) = (T : ℚ) / D := by
    rw [e5, hfacQ, hT]
    field_simp
  have hB1 : (4 ^ n - 1) * bernoulli (2 * n) / (n : ℚ) = ε * ((T : ℚ) / 2 ^ (2 * n - 1)) := by
    rw [hb, e4]
    field_simp
  have hB2 : (4 ^ n - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ) =
      ε * ((T : ℚ) / (4 ^ n * D)) := by
    rw [hb, hfacQ]
    field_simp
  rw [hA, hB1, hB2]
  rcases hε' with rfl | rfl
  · simp only [one_mul]
  · rw [neg_one_mul, neg_one_mul, Rat.num_neg_eq_neg_num, Rat.num_neg_eq_neg_num]
    push_cast
    rw [neg_div_neg_eq]

end OMA.A160469Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a160469.main := by
  exact OMA.A160469Sol.main_of_andre OMA.A160469Sol.andre
