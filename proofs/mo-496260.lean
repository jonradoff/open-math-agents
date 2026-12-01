import OMAStatements.S_mo_496260

namespace OMA.MO496260

open OMA.S_mo_496260

/-- Recursive Kleene–Brouwer comparison on lists. -/
def kbr : List ℕ → List ℕ → Prop
  | [], _ => False
  | _ :: _, [] => True
  | a :: s, b :: t => a < b ∨ (a = b ∧ kbr s t)

/-- The list form of `KB`. -/
def kbl (s t : List ℕ) : Prop :=
  (List.IsPrefix t s ∧ t ≠ s) ∨
    ∃ i : ℕ, ∃ hs : i < s.length, ∃ ht : i < t.length, s.take i = t.take i ∧ s[i] < t[i]

theorem kbl_iff_kbr : ∀ s t : List ℕ, kbl s t ↔ kbr s t
  | [], t => by
    simp only [kbl, kbr, iff_false]
    rintro (⟨h1, h2⟩ | ⟨i, hs, _⟩)
    · exact h2 (List.prefix_nil.mp h1)
    · simp at hs
  | a :: s, [] => by
    simp only [kbr, iff_true]
    left
    exact ⟨List.nil_prefix, (List.cons_ne_nil a s).symm⟩
  | a :: s, b :: t => by
    rw [kbr, ← kbl_iff_kbr s t]
    constructor
    · rintro (⟨hp, hne⟩ | ⟨i, hs, ht, htake, hlt⟩)
      · rw [List.cons_prefix_cons] at hp
        obtain ⟨rfl, hp⟩ := hp
        right
        exact ⟨rfl, Or.inl ⟨hp, fun h => hne (by rw [h])⟩⟩
      · cases i with
        | zero => left; simpa using hlt
        | succ j =>
          simp only [List.take_succ_cons, List.cons.injEq] at htake
          obtain ⟨rfl, htake⟩ := htake
          right
          exact ⟨rfl, Or.inr ⟨j, by simpa using hs, by simpa using ht, htake, by simpa using hlt⟩⟩
    · rintro (hlt | ⟨rfl, (⟨hp, hne⟩ | ⟨j, hs, ht, htake, hlt⟩)⟩)
      · right
        exact ⟨0, by simp, by simp, by simp, by simpa using hlt⟩
      · left
        exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, fun h => hne (List.cons.inj h).2⟩
      · right
        exact ⟨j + 1, by simpa using hs, by simpa using ht, by simp [htake], by simpa using hlt⟩

theorem kb_iff (d r : ℕ) (s t : Tree d r) : KB d r s t ↔ kbr s.1 t.1 :=
  kbl_iff_kbr s.1 t.1

theorem kbr_irrefl : ∀ s : List ℕ, ¬ kbr s s
  | [] => fun h => h
  | a :: s => by
    rw [kbr]
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl a h
    · exact kbr_irrefl s h

theorem kbr_trich : ∀ s t : List ℕ, kbr s t ∨ s = t ∨ kbr t s
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inr (Or.inr trivial)
  | _ :: _, [] => Or.inl trivial
  | a :: s, b :: t => by
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases kbr_trich s t with h | rfl | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inl h))

theorem kbr_append_left : ∀ (u s t : List ℕ), kbr (u ++ s) (u ++ t) ↔ kbr s t
  | [], s, t => Iff.rfl
  | a :: u, s, t => by
    rw [List.cons_append, List.cons_append, kbr, kbr_append_left u s t]
    simp

theorem kbr_not_ext : ∀ (u t : List ℕ), ¬ kbr u (u ++ t)
  | [], t => fun h => h
  | a :: u, t => by
    rw [List.cons_append, kbr]
    rintro (h | ⟨_, h⟩)
    · exact lt_irrefl a h
    · exact kbr_not_ext u t h

theorem kbr_left_of : ∀ (u s : List ℕ) (k : ℕ), kbr s (u ++ [k]) → ¬ u <+: s → kbr s u
  | [], s, k => fun _ h => (h List.nil_prefix).elim
  | a :: u, [], k => fun h _ => h.elim
  | a :: u, b :: s, k => by
    rw [List.cons_append, kbr, kbr]
    rintro (h | ⟨rfl, h⟩) hp
    · exact Or.inl h
    · refine Or.inr ⟨rfl, kbr_left_of u s k h ?_⟩
      intro h'
      exact hp (List.cons_prefix_cons.mpr ⟨rfl, h'⟩)

/-- Kleene–Brouwer accessibility for a prefix-closed tree without infinite branches. -/
theorem kb_acc (P : List ℕ → Prop) (hP : ∀ u v, P (u ++ v) → P u)
    (hwf : WellFounded (fun w u : List ℕ => P w ∧ ∃ k, w = u ++ [k])) :
    ∀ v, P v → Acc (fun x y => P x ∧ kbr x y) v := by
  have key : ∀ u, P u → (∀ s, P s → kbr s u → ¬ u <+: s → Acc (fun x y => P x ∧ kbr x y) s) →
      ∀ v, P v → u <+: v → Acc (fun x y => P x ∧ kbr x y) v := by
    intro u
    induction u using hwf.induction with
    | _ u IH =>
    intro hu HL
    have step1 : ∀ k, ∀ v, P v → (u ++ [k]) <+: v → Acc (fun x y => P x ∧ kbr x y) v := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k IH2 =>
      intro v hv hpv
      have hPk : P (u ++ [k]) := by
        obtain ⟨t, rfl⟩ := hpv
        exact hP _ _ hv
      refine IH (u ++ [k]) ⟨hPk, k, rfl⟩ hPk ?_ v hv hpv
      intro s hs hks hnp
      by_cases hus : u <+: s
      · obtain ⟨s', rfl⟩ := hus
        cases s' with
        | nil =>
          rw [List.append_nil] at hks
          exact absurd hks (kbr_not_ext u [k])
        | cons j s'' =>
          rw [kbr_append_left, kbr] at hks
          rcases hks with hjk | ⟨rfl, _⟩
          · exact IH2 j hjk (u ++ j :: s'') hs ⟨s'', by simp⟩
          · exact absurd ⟨s'', by simp⟩ hnp
      · exact HL s hs (kbr_left_of u s k hks hus) hus
    have step2 : Acc (fun x y => P x ∧ kbr x y) u := by
      constructor
      rintro s ⟨hs, hsu⟩
      by_cases hus : u <+: s
      · obtain ⟨s', rfl⟩ := hus
        cases s' with
        | nil =>
          rw [List.append_nil] at hsu
          exact absurd hsu (kbr_irrefl u)
        | cons j s'' => exact step1 j (u ++ j :: s'') hs ⟨s'', by simp⟩
      · exact HL s hs hsu hus
    intro v hv huv
    obtain ⟨v', rfl⟩ := huv
    cases v' with
    | nil => simpa using step2
    | cons j v'' => exact step1 j (u ++ j :: v'') hv ⟨v'', by simp⟩
  intro v hv
  exact key [] (hP [] v (by simpa using hv)) (fun s _ _ h => (h List.nil_prefix).elim) v hv
    List.nil_prefix

theorem kb_wf_sub (P : List ℕ → Prop) (hP : ∀ u v, P (u ++ v) → P u)
    (hwf : WellFounded (fun w u : List ℕ => P w ∧ ∃ k, w = u ++ [k])) :
    WellFounded (fun x y : {l // P l} => kbr x.1 y.1) := by
  constructor
  intro x
  have h := kb_acc P hP hwf x.1 x.2
  have h2 : Acc (InvImage (fun a b => P a ∧ kbr a b) Subtype.val) x := InvImage.accessible _ h
  exact Subrelation.accessible (fun {a b} hab => ⟨a.2, hab⟩) h2

theorem inTree_prefix (d r : ℕ) (u v : List ℕ) (h : InTree d r (u ++ v)) : InTree d r u := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun S hS hne hlt => hc S (hS.trans ?_) hne ?_⟩
  · intro x hx
    simp only [Finset.mem_Icc, List.length_append] at hx ⊢
    omega
  · have hm : S.min' hne - 1 < u.length := by
      have := hS (S.min'_mem hne)
      simp only [Finset.mem_Icc] at this
      omega
    rw [List.getD_append _ _ _ _ hm]
    exact hlt

/-- Length bound data for `T_{1,2}`. -/
def bnd (u : List ℕ) : ℕ := u.getD 0 0 + (u.take (u.getD 0 0 + 1)).sum

theorem len_le_bnd (u : List ℕ) (hu : InTree 1 2 u) : u.length ≤ bnd u := by
  classical
  obtain ⟨c, hc⟩ := hu
  have hmono (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 u.length)
      (hne : S.Nonempty) (x : Fin 2) (hx : ∀ j ∈ S, c {j} = x) :
      S.card ≤ u.getD (S.min' hne - 1) 0 := by
    by_contra h
    obtain ⟨A, B, hA, hB, hAc, hBc, hnecol⟩ := hc S hS hne (by omega)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAc
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hBc
    exact hnecol ((hx a (hA (by simp))).trans (hx b (hB (by simp))).symm)
  by_cases hn : u.length = 0
  · simp [hn]
  have hnpos : 1 ≤ u.length := by omega
  let C₁ := (Finset.Icc 1 u.length).filter (fun j => c {j} = c {1})
  let C₂ := (Finset.Icc 1 u.length).filter (fun j => c {j} ≠ c {1})
  have h₁sub : C₁ ⊆ Finset.Icc 1 u.length := Finset.filter_subset _ _
  have h₂sub : C₂ ⊆ Finset.Icc 1 u.length := Finset.filter_subset _ _
  have h1mem : 1 ∈ C₁ := by simp [C₁, hnpos]
  have h₁ne : C₁.Nonempty := ⟨1, h1mem⟩
  have hmin₁ : C₁.min' h₁ne = 1 := by
    apply le_antisymm
    · exact Finset.min'_le _ _ h1mem
    · exact Finset.le_min' _ _ _ (fun j hj => (Finset.mem_Icc.mp (h₁sub hj)).1)
  have h₁ : C₁.card ≤ u.getD 0 0 := by
    have h := hmono C₁ h₁sub h₁ne (c {1}) (by
      intro j hj
      exact (Finset.mem_filter.mp hj).2)
    simpa [hmin₁] using h
  have hcard : C₁.card + C₂.card = u.length := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 u.length)
      (fun j => c {j} = c {1})
    simpa [C₁, C₂] using h
  by_cases h₂ne : C₂.Nonempty
  · let m := C₂.min' h₂ne
    have hmmem : m ∈ C₂ := Finset.min'_mem _ _
    have hmrange : 1 ≤ m ∧ m ≤ u.length := Finset.mem_Icc.mp (h₂sub hmmem)
    have hcol : ∀ p q z : Fin 2, p ≠ z → q ≠ z → p = q := by decide
    have h₂ : C₂.card ≤ u.getD (m - 1) 0 := by
      apply hmono C₂ h₂sub h₂ne (c {m})
      intro j hj
      exact hcol _ _ _ (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hmmem).2
    have hbelow : Finset.Icc 1 (m - 1) ⊆ C₁ := by
      intro j hj
      obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
      have hjrange : j ∈ Finset.Icc 1 u.length := Finset.mem_Icc.mpr ⟨hjlo, by omega⟩
      have hjcol : c {j} = c {1} := by
        by_contra h
        have hj₂ : j ∈ C₂ := Finset.mem_filter.mpr ⟨hjrange, h⟩
        have hmin : m ≤ j := Finset.min'_le _ _ hj₂
        omega
      exact Finset.mem_filter.mpr ⟨hjrange, hjcol⟩
    have hindex : m - 1 ≤ u.getD 0 0 := by
      have h := Finset.card_le_card hbelow
      have h' : m - 1 ≤ C₁.card := by simpa using h
      omega
    have hi : m - 1 < u.length := by omega
    have hitake : m - 1 < (u.take (u.getD 0 0 + 1)).length := by
      simp only [List.length_take]
      omega
    have hmem : u.getD (m - 1) 0 ∈ u.take (u.getD 0 0 + 1) := by
      rw [List.getD_eq_getElem u 0 hi]
      have h := List.getElem_mem hitake
      simpa only [List.getElem_take] using h
    have hsum := List.le_sum_of_mem hmem
    unfold bnd
    omega
  · have hzero : C₂.card = 0 := by
      have hempty : C₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h₂ne
      simp [hempty]
    unfold bnd
    omega

/-- A measure on `T_{1,2}` that drops from a node to each child. -/
def mu (u : List ℕ) : ℕ × ℕ :=
  if u = [] then (2, 0) else if u.length ≤ u.getD 0 0 then (1, u.getD 0 0 - u.length)
  else (0, bnd u - u.length)

theorem child_wf : WellFounded (fun w u : List ℕ => InTree 1 2 w ∧ ∃ k, w = u ++ [k]) := by
  have h : ∀ {w u : List ℕ}, (InTree 1 2 w ∧ ∃ k, w = u ++ [k]) →
      Prod.Lex (· < ·) (· < ·) (mu w) (mu u) := by
    intro w u hw
    obtain ⟨hw, k, rfl⟩ := hw
    by_cases hu : u = []
    · subst u
      simp only [List.nil_append, mu, List.cons_ne_nil, ↓reduceIte]
      split_ifs
      · exact Prod.Lex.left _ _ (by omega)
      · exact Prod.Lex.left _ _ (by omega)
    · have hn : u ++ [k] ≠ [] := by simp
      have hz : 0 < u.length := by
        cases u <;> simp_all
      have hd : (u ++ [k]).getD 0 0 = u.getD 0 0 :=
        List.getD_append u [k] 0 0 hz
      have hl : (u ++ [k]).length = u.length + 1 := by simp
      by_cases hle : u.length ≤ u.getD 0 0
      · by_cases hle' : (u ++ [k]).length ≤ (u ++ [k]).getD 0 0
        · simp only [mu, hu, hn, if_false, hle, hle', if_true]
          apply Prod.Lex.right
          simp only [hd, hl] at hle' ⊢
          omega
        · simp only [mu, hu, hn, if_false, hle, hle', if_true]
          exact Prod.Lex.left _ _ (by omega)
      · have hle' : ¬ (u ++ [k]).length ≤ (u ++ [k]).getD 0 0 := by
          rw [hd, hl]
          omega
        have hb : bnd (u ++ [k]) = bnd u := by
          unfold bnd
          rw [hd, List.take_append_of_le_length (by omega : u.getD 0 0 + 1 ≤ u.length)]
        have hbound := len_le_bnd (u ++ [k]) hw
        rw [hl, hb] at hbound
        simp only [mu, hu, hn, if_false, hle, hle']
        apply Prod.Lex.right
        rw [hb, hl]
        omega
  exact Subrelation.wf h
    (InvImage.wf mu (WellFounded.prod_lex wellFounded_lt wellFounded_lt))

theorem kb12_wf : WellFounded (KB 1 2) :=
  Subrelation.wf (fun {x y} h => (kb_iff 1 2 x y).1 h)
    (kb_wf_sub (InTree 1 2) (inTree_prefix 1 2) child_wf)

instance wo12 : IsWellOrder (Tree 1 2) (KB 1 2) where
  wf := kb12_wf
  trichotomous a b hab hba := by
    rcases kbr_trich a.1 b.1 with h | h | h
    · exact absurd ((kb_iff 1 2 a b).2 h) hab
    · exact Subtype.ext h
    · exact absurd ((kb_iff 1 2 b a).2 h) hba

theorem kbType_eq (d r : ℕ) [IsWellOrder (Tree d r) (KB d r)] :
    kbType d r = Ordinal.type (KB d r) := by
  have hset : {o : Ordinal.{0} |
      Nonempty (RelIso (KB d r) ((· < ·) : o.ToType → o.ToType → Prop))} =
      {Ordinal.type (KB d r)} := by
    ext o
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e⟩
      exact ((Ordinal.type_eq.2 ⟨e⟩).trans (Ordinal.type_toType o)).symm
    · rintro rfl
      exact Ordinal.type_eq.1 (Ordinal.type_toType _).symm
  unfold kbType
  rw [hset, csInf_singleton]

theorem head_ne_zero (t : List ℕ) (ht : InTree 1 3 t) (s : List ℕ) : t ≠ 0 :: s := by
  rintro rfl
  obtain ⟨c, hc⟩ := ht
  have hS : ({1} : Finset ℕ) ⊆ Finset.Icc 1 (0 :: s).length := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    simp [hx]
  obtain ⟨A, B, hA, hB, hAc, hBc, hAB⟩ := hc {1} hS (Finset.singleton_nonempty 1) (by simp)
  have hA1 : A = {1} := Finset.eq_of_subset_of_card_le hA (by simp [hAc])
  have hB1 : B = {1} := Finset.eq_of_subset_of_card_le hB (by simp [hBc])
  exact hAB (by rw [hA1, hB1])

theorem cons_one_mem (b : List ℕ) (hb : InTree 1 2 b) : InTree 1 3 (1 :: b) := by
  classical
  obtain ⟨c, hc⟩ := hb
  let c' : Finset ℕ → Fin 3 := fun A =>
    if 1 ∈ A then 2 else (c (A.image (fun x => x - 1))).castSucc
  refine ⟨c', ?_⟩
  intro S hS hne hlt
  have hm : 1 ≤ S.min' hne := (Finset.mem_Icc.mp (hS (S.min'_mem hne))).1
  by_cases he : S.min' hne = 1
  · have hcard : 1 < S.card := by simpa [he] using hlt
    obtain ⟨j, hj, hjne⟩ := Finset.exists_mem_ne hcard 1
    have hOne : 1 ∈ S := he ▸ S.min'_mem hne
    refine ⟨{1}, {j}, Finset.singleton_subset_iff.mpr hOne,
      Finset.singleton_subset_iff.mpr hj, by simp, by simp, ?_⟩
    dsimp [c']
    simp only [Finset.mem_singleton, if_neg (Ne.symm hjne)]
    intro hh
    have hv := congrArg Fin.val hh
    have hbound := (c (({j} : Finset ℕ).image (fun x => x - 1))).isLt
    simp only [Fin.val_castSucc] at hv
    change 2 = _ at hv
    omega
  · have hm2 : 2 ≤ S.min' hne := by omega
    have hx2 : ∀ x ∈ S, 2 ≤ x := by
      intro x hx
      have := S.min'_le x hx
      omega
    let T := S.image (fun x => x - 1)
    have hTne : T.Nonempty := hne.image _
    have hTsub : T ⊆ Finset.Icc 1 b.length := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy2 := hx2 y hy
      have hyb := (Finset.mem_Icc.mp (hS hy)).2
      simp only [List.length_cons] at hyb
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hTcard : T.card = S.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      have hxge := hx2 x hx
      have hyge := hx2 y hy
      change x - 1 = y - 1 at hxy
      omega
    have hTmin : T.min' hTne = S.min' hne - 1 := by
      exact Finset.min'_image (fun x y hxy => Nat.sub_le_sub_right hxy 1) S hTne
    have hTlt : b.getD (T.min' hTne - 1) 0 < T.card := by
      rw [hTmin, hTcard]
      have hi : S.min' hne - 1 = (S.min' hne - 1 - 1) + 1 := by omega
      rw [hi] at hlt
      simpa using hlt
    obtain ⟨A, B, hA, hB, hAc, hBc, hcol⟩ := hc T hTsub hTne hTlt
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAc
    obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hBc
    have haT : a ∈ T := hA (Finset.mem_singleton_self a)
    have hdT : d ∈ T := hB (Finset.mem_singleton_self d)
    have ha : 1 ≤ a := (Finset.mem_Icc.mp (hTsub haT)).1
    have hd : 1 ≤ d := (Finset.mem_Icc.mp (hTsub hdT)).1
    have hlift : ∀ x ∈ T, x + 1 ∈ S := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy2 := hx2 y hy
      have hyEq : y - 1 + 1 = y := by omega
      simpa [hyEq] using hy
    refine ⟨{a + 1}, {d + 1}, Finset.singleton_subset_iff.mpr (hlift a haT),
      Finset.singleton_subset_iff.mpr (hlift d hdT), by simp, by simp, ?_⟩
    have ha1 : 1 ≠ a + 1 := by omega
    have hd1 : 1 ≠ d + 1 := by omega
    dsimp [c']
    simp only [Finset.mem_singleton, if_neg ha1, if_neg hd1,
      Finset.image_singleton, Nat.add_sub_cancel]
    intro hh
    exact hcol (Fin.castSucc_injective 2 hh)

theorem cons_one_mem' (b : List ℕ) (hb : InTree 1 3 (1 :: b)) : InTree 1 2 b := by
  classical
  obtain ⟨c, hc⟩ := hb
  have havoid : ∀ j : ℕ, 2 ≤ j → j ≤ b.length + 1 → c {j} ≠ c {1} := by
    intro j hj hjb heq
    have hsub : ({1, j} : Finset ℕ) ⊆ Finset.Icc 1 (1 :: b).length := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Icc, List.length_cons]
      rcases hx with rfl | rfl <;> omega
    have hne : ({1, j} : Finset ℕ).Nonempty := Finset.insert_nonempty _ _
    have hmin : ({1, j} : Finset ℕ).min' hne = 1 := by
      rw [Finset.min'_pair, min_eq_left (by omega)]
    have hcard : ({1, j} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    have hlt : (1 :: b).getD (({1, j} : Finset ℕ).min' hne - 1) 0 <
        ({1, j} : Finset ℕ).card := by
      rw [hmin, hcard]
      simp
    obtain ⟨A, B, hA, hB, hAc, hBc, hcol⟩ := hc {1, j} hsub hne hlt
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAc
    obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hBc
    have ha := hA (Finset.mem_singleton_self a)
    have hd := hB (Finset.mem_singleton_self d)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hd
    rcases ha with rfl | rfl <;> rcases hd with rfl | rfl
    · exact hcol rfl
    · exact hcol heq.symm
    · exact hcol heq
    · exact hcol rfl
  let g : Fin 3 := c {1}
  let g1 : Fin 3 := if g = 0 then 1 else 0
  have hg1 : g1 ≠ g := by
    dsimp [g1]
    split_ifs with h
    · rw [h]
      decide
    · exact Ne.symm h
  have hfin : ∀ x y z w : Fin 3, w ≠ z → x ≠ z → y ≠ z → x ≠ y →
      (if x = w then (0 : Fin 2) else 1) ≠ (if y = w then 0 else 1) := by
    decide
  refine ⟨fun A => if c (A.image (fun n => n + 1)) = g1 then 0 else 1, ?_⟩
  intro S hS hne hlt
  let T := S.image (fun n => n + 1)
  have hTne : T.Nonempty := hne.image _
  have hTsub : T ⊆ Finset.Icc 1 (1 :: b).length := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := hS hi
    simp only [Finset.mem_Icc, List.length_cons] at hi' ⊢
    omega
  have hmin : T.min' hTne = S.min' hne + 1 := by
    exact Finset.min'_image (fun a d h => Nat.add_le_add_right h 1) S hTne
  have hcard : T.card = S.card := by
    exact Finset.card_image_of_injective S (fun a d h => by omega)
  have hmpos : 1 ≤ S.min' hne := (Finset.mem_Icc.mp (hS (S.min'_mem hne))).1
  have hget : (1 :: b).getD (T.min' hTne - 1) 0 = b.getD (S.min' hne - 1) 0 := by
    rw [hmin]
    have hm : S.min' hne = (S.min' hne - 1) + 1 := by omega
    conv_lhs => rw [hm]
    simp
  obtain ⟨A, B, hA, hB, hAc, hBc, hcol⟩ :=
    hc T hTsub hTne (by rw [hget, hcard]; exact hlt)
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hAc
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hBc
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hA (Finset.mem_singleton_self a))
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hB (Finset.mem_singleton_self d))
  have hi' := Finset.mem_Icc.mp (hS hi)
  have hj' := Finset.mem_Icc.mp (hS hj)
  refine ⟨{i}, {j}, Finset.singleton_subset_iff.mpr hi,
    Finset.singleton_subset_iff.mpr hj, by simp, by simp, ?_⟩
  simp only [Finset.image_singleton]
  exact hfin _ _ g g1 hg1 (havoid _ (by omega) (by omega))
    (havoid _ (by omega) (by omega)) hcol

/-- The map `b ↦ 1 :: b`. -/
def emb (b : Tree 1 2) : Tree 1 3 := ⟨1 :: b.1, cons_one_mem b.1 b.2⟩

theorem emb_rel (a b : Tree 1 2) : KB 1 3 (emb a) (emb b) ↔ KB 1 2 a b := by
  rw [kb_iff, kb_iff]
  show kbr (1 :: a.1) (1 :: b.1) ↔ kbr a.1 b.1
  rw [kbr]
  simp

/-- `b ↦ 1 :: b` is an initial segment embedding. -/
noncomputable def initSeg : InitialSeg (KB 1 2) (KB 1 3) where
  toFun := emb
  inj' := by
    intro a b h
    apply Subtype.ext
    have := congrArg Subtype.val h
    simpa [emb] using this
  map_rel_iff' := emb_rel _ _
  mem_range_of_rel' := by
    intro a b h
    rw [kb_iff] at h
    obtain ⟨bl, hb⟩ := b
    cases bl with
    | nil => exact h.elim
    | cons x s =>
      change kbr (x :: s) (1 :: a.1) at h
      rw [kbr] at h
      rcases h with hx | ⟨rfl, _⟩
      · have hx0 : x = 0 := by omega
        subst hx0
        exact absurd rfl (head_ne_zero _ hb s)
      · exact ⟨⟨s, cons_one_mem' s hb⟩, rfl⟩

theorem nil_mem (d r : ℕ) (hr : 1 ≤ r) : InTree d r [] :=
  ⟨fun _ => ⟨0, hr⟩, fun S hS hne _ => by
    exfalso
    obtain ⟨x, hx⟩ := hne
    have := hS hx
    simp at this⟩

theorem initSeg_not_surj : ¬ Function.Surjective initSeg := by
  intro h
  obtain ⟨a, ha⟩ := h ⟨[], nil_mem 1 3 (by norm_num)⟩
  have := congrArg Subtype.val ha
  change 1 :: a.1 = [] at this
  exact List.cons_ne_nil _ _ this

end OMA.MO496260

open OMA.S_mo_496260 OMA.MO496260 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496260.main) := by
  rintro ⟨h1, -⟩
  have heq := h1 1 2 3 le_rfl le_rfl (by norm_num)
  rw [kbType_eq 1 2] at heq
  have hne : S_mo_496260.kbType 1 3 ≠ 0 := by
    rw [← heq]
    haveI : Nonempty (S_mo_496260.Tree 1 2) := ⟨⟨[], nil_mem 1 2 (by norm_num)⟩⟩
    exact Ordinal.type_ne_zero_of_nonempty _
  obtain ⟨o, ⟨e⟩⟩ : ∃ o : Ordinal.{0},
      Nonempty (RelIso (S_mo_496260.KB 1 3) ((· < ·) : o.ToType → o.ToType → Prop)) := by
    by_contra hcon
    apply hne
    have hempty : {o : Ordinal.{0} |
        Nonempty (RelIso (S_mo_496260.KB 1 3) ((· < ·) : o.ToType → o.ToType → Prop))} = ∅ := by
      ext o
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hcon ⟨o, h⟩
    unfold kbType
    rw [hempty, Ordinal.sInf_empty]
  haveI : IsWellOrder (S_mo_496260.Tree 1 3) (S_mo_496260.KB 1 3) := e.toRelEmbedding.isWellOrder
  rw [kbType_eq 1 3] at heq
  exact (initSeg.toPrincipalSeg initSeg_not_surj).ordinal_type_lt.ne heq
