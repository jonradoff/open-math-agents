import OMAStatements.S_mo_91503

namespace Sol91503

open OMA.S_mo_91503
open Classical
open scoped BigOperators

/-- The edges of `G` with at least one end in `S`. -/
def touch {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (u ∈ S ∨ v ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

lemma tw_of_touch {n : ℕ} (H : SimpleGraph (Fin n)) (w : ℕ) (S : Finset (Fin n))
    (hS : S.card ≤ w) (hH : ∀ u v, H.Adj u v → u ∈ S ∨ v ∈ S) :
    HasTreewidthAtMost H w := by
  classical
  cases n with
  | zero =>
      refine ⟨1, ⊥, SimpleGraph.IsTree.of_subsingleton, fun _ => ∅, ?_, ?_, ?_⟩
      · intro i
        simp
      · intro u
        exact Fin.elim0 u
      · intro v
        exact Fin.elim0 v
  | succ k =>
      refine ⟨k + 1, SimpleGraph.starGraph (0 : Fin (k + 1)),
        SimpleGraph.isTree_starGraph _, fun i => insert i S, ?_, ?_, ?_⟩
      · intro i
        exact (Finset.card_insert_le i S).trans (Nat.add_le_add_right hS 1)
      · intro u v huv
        rcases hH u v huv with hu | hv
        · exact ⟨v, Finset.mem_insert_of_mem hu, Finset.mem_insert_self v S⟩
        · exact ⟨u, Finset.mem_insert_self u S, Finset.mem_insert_of_mem hv⟩
      · intro v
        by_cases hv : v ∈ S
        · have heq : {i : Fin (k + 1) | v ∈ insert i S} = Set.univ := by
            ext i
            simp [hv]
          rw [heq]
          exact (SimpleGraph.induceUnivIso _).connected_iff.mpr
            (SimpleGraph.isTree_starGraph (0 : Fin (k + 1))).connected
        · have heq : {i : Fin (k + 1) | v ∈ insert i S} = {v} := by
            ext i
            simp [hv, eq_comm]
          rw [heq]
          exact SimpleGraph.Connected.of_subsingleton

lemma canRetain_of_family {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ) (p : ℝ)
    {ι : Type} [Fintype ι] (ν : ι → ℝ) (f : ι → SimpleGraph (Fin n))
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hν0 : ∀ i, 0 ≤ ν i) (hν1 : ∑ i, ν i = 1)
    (hgood : ∀ i, ν i ≠ 0 → f i ≤ G ∧ HasTreewidthAtMost (f i) w)
    (hret : ∀ e ∈ G.edgeSet, p ≤ ∑ i, if e ∈ (f i).edgeSet then ν i else 0) :
    CanRetain G w p := by
  classical
  unfold CanRetain
  refine ⟨hp, (fun H => ∑ i, if f i = H then ν i else 0), ?_, ?_, ?_, ?_⟩
  · intro H
    apply Finset.sum_nonneg
    intro i hi
    split_ifs
    · exact hν0 i
    · exact le_rfl
  · rw [Finset.sum_comm]
    simpa using hν1
  · intro H hH
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hH
    split_ifs at hne with hf
    · simpa only [← hf] using hgood i hne
    · exact (hne rfl).elim
  · intro e he
    have heq :
        (∑ H : SimpleGraph (Fin n),
          if e ∈ H.edgeSet then (∑ i, if f i = H then ν i else 0) else 0) =
        ∑ i, if e ∈ (f i).edgeSet then ν i else 0 := by
      calc
        _ = ∑ H : SimpleGraph (Fin n), ∑ i,
            if f i = H then (if e ∈ (f i).edgeSet then ν i else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro H hH
          by_cases hmem : e ∈ H.edgeSet
          · rw [if_pos hmem]
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hf : f i = H <;> simp [hf, hmem]
          · rw [if_neg hmem]
            symm
            apply Finset.sum_eq_zero
            intro i hi
            by_cases hf : f i = H <;> simp [hf, hmem]
        _ = _ := by
          rw [Finset.sum_comm]
          simp
    rw [heq]
    exact hret e he

namespace W1

lemma choose_identity (n w : ℕ) :
    n.choose 2 * (n - 2).choose w = n.choose w * (n - w).choose 2 := by
  have h1 := Nat.choose_mul (n := n) (k := w + 2) (s := 2) (by omega)
  have h2 := Nat.choose_mul (n := n) (k := w + 2) (s := w) (by omega)
  have h3 : (w + 2).choose w = (w + 2).choose 2 := Nat.choose_symm_add
  rw [Nat.add_sub_cancel] at h1
  rw [Nat.add_sub_cancel_left, h3] at h2
  rw [← h1, ← h2]

lemma count_eq (n w : ℕ) (hn : w + 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card = w ∧ (a ∈ S ∨ b ∈ S))).card
      + (n - 2).choose w = n.choose w := by
  have key := Finset.card_filter_add_card_filter_not
    (s := Finset.powersetCard w (Finset.univ : Finset (Fin n)))
    (fun S : Finset (Fin n) => a ∈ S ∨ b ∈ S)
  have hX : (Finset.powersetCard w (Finset.univ : Finset (Fin n))).filter
      (fun S => a ∈ S ∨ b ∈ S)
      = Finset.univ.filter (fun S : Finset (Fin n) => S.card = w ∧ (a ∈ S ∨ b ∈ S)) := by
    ext S
    simp [Finset.mem_powersetCard]
  have hY : (Finset.powersetCard w (Finset.univ : Finset (Fin n))).filter
      (fun S => ¬(a ∈ S ∨ b ∈ S))
      = Finset.powersetCard w ((Finset.univ.erase a).erase b) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact h2 (Or.inr hx)
      · rintro rfl
        exact h2 (Or.inl hx)
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rintro (h | h)
      · have := h1 h
        simp at this
      · have := h1 h
        simp at this
  have hcard : ((Finset.univ.erase a).erase b).card = n - 2 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
    · omega
    · exact Finset.mem_univ a
    · simp [Ne.symm hab]
  rw [hX, hY, Finset.card_powersetCard, Finset.card_powersetCard, hcard, Finset.card_univ,
    Fintype.card_fin] at key
  exact key

end W1

lemma retain_prob (n w : ℕ) (hn : w + 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    (∑ S : Finset (Fin n),
      if S.card = w ∧ (a ∈ S ∨ b ∈ S) then (1 : ℝ) / (n.choose w : ℝ) else 0)
      = worstCaseRetention n w := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc := W1.count_eq n w hn a b hab
  have hid := W1.choose_identity n w
  have hN : (0 : ℝ) < (n.choose w : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hK : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc' : ((Finset.univ.filter
      (fun S : Finset (Fin n) => S.card = w ∧ (a ∈ S ∨ b ∈ S))).card : ℝ)
      = (n.choose w : ℝ) - ((n - 2).choose w : ℝ) := by
    have : ((Finset.univ.filter
        (fun S : Finset (Fin n) => S.card = w ∧ (a ∈ S ∨ b ∈ S))).card : ℝ)
        + ((n - 2).choose w : ℝ) = (n.choose w : ℝ) := by exact_mod_cast hc
    linarith
  have hid' : (n.choose 2 : ℝ) * ((n - 2).choose w : ℝ)
      = (n.choose w : ℝ) * ((n - w).choose 2 : ℝ) := by exact_mod_cast hid
  unfold worstCaseRetention
  rw [hc']
  have e1 : ((n.choose w : ℝ) - ((n - 2).choose w : ℝ)) * (1 / (n.choose w : ℝ))
      = 1 - ((n - 2).choose w : ℝ) / (n.choose w : ℝ) := by
    field_simp
  have e2 : ((n - 2).choose w : ℝ) / (n.choose w : ℝ)
      = ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ) := by
    rw [div_eq_div_iff (ne_of_gt hN) (ne_of_gt hK)]
    linear_combination hid'
  rw [e1, e2]

lemma wcr_mem (n w : ℕ) : worstCaseRetention n w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold worstCaseRetention
  have h1 : ((n - w).choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le n w)
  have h0 : (0 : ℝ) ≤ ((n - w).choose 2 : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (n.choose 2 : ℝ) := by positivity
  have h3 : ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ) ≤ 1 := div_le_one_of_le₀ h1 h2
  have h4 : 0 ≤ ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ) := div_nonneg h0 h2
  constructor
  · linarith
  · linarith

lemma wcr_eq_one (n w : ℕ) (h : n ≤ w + 1) : worstCaseRetention n w = 1 := by
  unfold worstCaseRetention
  have : (n - w).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [this]

lemma part1a (n w : ℕ) (G : SimpleGraph (Fin n)) :
    CanRetain G w (worstCaseRetention n w) := by
  by_cases hn : w + 2 ≤ n
  · have hC : (0 : ℝ) < (n.choose w : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    refine canRetain_of_family G w (worstCaseRetention n w) (ι := Finset (Fin n))
      (fun S => if S.card = w then (1 : ℝ) / (n.choose w : ℝ) else 0)
      (fun S => touch G S) (wcr_mem n w) ?_ ?_ ?_ ?_
    · intro S
      split_ifs
      · positivity
      · exact le_refl 0
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = w)).card
          = n.choose w := by
        rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      field_simp
    · intro S hS
      have hcard : S.card = w := by
        by_contra h
        exact hS (if_neg h)
      refine ⟨fun u v h => h.1, ?_⟩
      exact tw_of_touch (touch G S) w S hcard.le (fun u v h => h.2)
    · intro e he
      induction e using Sym2.ind with
      | h a b =>
        have hab : G.Adj a b := he
        have hne : a ≠ b := hab.ne
        rw [← retain_prob n w hn a b hne]
        apply le_of_eq
        apply Finset.sum_congr rfl
        intro S _
        have hiff : (s(a, b) ∈ (touch G S).edgeSet) ↔ (a ∈ S ∨ b ∈ S) := by
          rw [SimpleGraph.mem_edgeSet]
          exact ⟨fun h => h.2, fun h => ⟨hab, h⟩⟩
        by_cases h1 : a ∈ S ∨ b ∈ S
        · by_cases h2 : S.card = w
          · simp [hiff, h1, h2]
          · simp [hiff, h1, h2]
        · simp [hiff, h1]
  · have h1 : worstCaseRetention n w = 1 := wcr_eq_one n w (by omega)
    have htw : HasTreewidthAtMost G w := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        exact tw_of_touch G w ∅ (by simp) (fun u _ _ => Fin.elim0 u)
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        refine tw_of_touch G w (Finset.univ.erase 0) ?_ ?_
        · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        · intro u v huv
          by_cases hu : u = 0
          · right
            have : v ≠ 0 := by
              intro hv
              exact huv.ne (hu.trans hv.symm)
            simpa using this
          · left
            simpa using hu
    refine canRetain_of_family G w (worstCaseRetention n w) (ι := Unit)
      (fun _ => 1) (fun _ => G) (wcr_mem n w) ?_ ?_ ?_ ?_
    · intro _
      exact zero_le_one
    · simp
    · intro _ _
      exact ⟨le_refl G, htw⟩
    · intro e he
      rw [h1]
      simp [he]

namespace CodexW79048

lemma leaf_only {α : Type} (T : SimpleGraph α) (bag : α → Finset (Fin n))
    {l q : α} (hq : ∀ z, T.Adj l z → z = q) {u : Fin n}
    (hc : (T.induce {i | u ∈ bag i}).Connected)
    (hul : u ∈ bag l) (huq : u ∉ bag q) :
    ∀ i, u ∈ bag i → i = l := by
  intro i hi
  by_contra hne
  obtain ⟨p⟩ := hc.preconnected ⟨l, hul⟩ ⟨i, hi⟩
  have hn : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne (by
    intro he
    exact hne (congrArg Subtype.val he).symm)
  have ha : T.Adj l p.snd.val := p.adj_snd hn
  have he := hq _ ha
  exact huq (he ▸ p.snd.property)

lemma trim_connected {α : Type} (T : SimpleGraph α) (bag : α → Finset (Fin n))
    {l q : α} (hq : ∀ z, T.Adj l z → z = q) (hql : q ≠ l)
    {u : Fin n} (hc : (T.induce {i | u ∈ bag i}).Connected)
    (hk : u ∈ bag l → u ∈ bag q) :
    ((T.induce {l}ᶜ).induce {i | u ∈ bag i.val}).Connected := by
  let C := T.induce {i | u ∈ bag i}
  let S : Set {i // u ∈ bag i} := {i | i.val ≠ l}
  have hp : (C.induce S).Preconnected := hc.preconnected.induce_of_degree_eq_one (by
    intro z hz a ha b hb
    have hz' : z.val = l := by
      by_contra hne
      exact hz hne
    apply Subtype.ext
    have ha' : T.Adj l a.val := by simpa [C, hz'] using ha
    have hb' : T.Adj l b.val := by simpa [C, hz'] using hb
    exact (hq _ ha').trans (hq _ hb').symm)
  let f : C.induce S →g ((T.induce {l}ᶜ).induce {i | u ∈ bag i.val}) :=
    { toFun := fun i => ⟨⟨i.val.val, i.property⟩, i.val.property⟩
      map_rel' := fun h => h }
  have hf : Function.Surjective f := by
    rintro ⟨⟨i, hi⟩, hu⟩
    exact ⟨⟨⟨i, hu⟩, hi⟩, rfl⟩
  refine { preconnected := hp.map f hf, nonempty := ?_ }
  obtain ⟨⟨i, hi⟩⟩ := hc.nonempty
  by_cases hil : i = l
  · subst i
    exact ⟨⟨⟨q, hql⟩, hk hi⟩⟩
  · exact ⟨⟨⟨i, hil⟩, hi⟩⟩

lemma find_bag {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hU : U.Nonempty) :
    ∀ k, ∀ (α : Type) [Fintype α], Fintype.card α = k →
    ∀ (T : SimpleGraph α), T.IsTree → ∀ (bag : α → Finset (Fin n)),
    (∀ u ∈ U, (T.induce {i | u ∈ bag i}).Connected) →
    (∀ u ∈ U, ∀ v ∈ U, H.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) →
    ∃ u ∈ U, ∃ i, u ∈ bag i ∧ ∀ v ∈ U, H.Adj u v → v ∈ bag i := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro α inst hcard T hT bag hc he
    cases subsingleton_or_nontrivial α with
    | inl hs =>
      let := hs
      obtain ⟨u, hu⟩ := hU
      obtain ⟨⟨i, hi⟩⟩ := (hc u hu).nonempty
      refine ⟨u, hu, i, hi, ?_⟩
      intro v hv huv
      obtain ⟨j, _, hj⟩ := he u hu v hv huv
      simpa only [Subsingleton.elim j i] using hj
    | inr hn =>
      let := hn
      obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨q, hlq, hq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
      have hql : q ≠ l := hlq.ne.symm
      by_cases hx : ∃ u ∈ U, u ∈ bag l ∧ u ∉ bag q
      · obtain ⟨u, hu, hul, huq⟩ := hx
        have ho := CodexW79048.leaf_only T bag hq (hc u hu) hul huq
        refine ⟨u, hu, l, hul, ?_⟩
        intro v hv huv
        obtain ⟨i, hui, hvi⟩ := he u hu v hv huv
        simpa only [ho i hui] using hvi
      · have hk : ∀ u ∈ U, u ∈ bag l → u ∈ bag q := by
          intro u hu hul
          by_contra huq
          exact hx ⟨u, hu, hul, huq⟩
        let β := {i : α // i ∈ ({l}ᶜ : Set α)}
        let T' : SimpleGraph β := T.induce {l}ᶜ
        have hsmall : Fintype.card β < k := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := l) (by simp)
        have ht : T'.IsTree :=
          ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl,
            hT.isAcyclic.induce _⟩
        have hc' : ∀ u ∈ U, (T'.induce {i | u ∈ bag i.val}).Connected := by
          intro u hu
          exact CodexW79048.trim_connected T bag hq hql (hc u hu) (hk u hu)
        have he' : ∀ u ∈ U, ∀ v ∈ U, H.Adj u v →
            ∃ i : β, u ∈ bag i.val ∧ v ∈ bag i.val := by
          intro u hu v hv huv
          obtain ⟨i, hui, hvi⟩ := he u hu v hv huv
          by_cases hil : i = l
          · subst i
            exact ⟨⟨q, hql⟩, hk u hu hui, hk v hv hvi⟩
          · exact ⟨⟨i, hil⟩, hui, hvi⟩
        obtain ⟨u, hu, i, hui, hi⟩ :=
          ih (Fintype.card β) hsmall β rfl T' ht (fun i => bag i.val) hc' he'
        exact ⟨u, hu, i.val, hui, hi⟩

end CodexW79048

lemma tw_degenerate {n : ℕ} (H : SimpleGraph (Fin n)) (w : ℕ) (h : HasTreewidthAtMost H w)
    (U : Finset (Fin n)) (hU : U.Nonempty) :
    ∃ u ∈ U, (U.filter (fun x => H.Adj u x)).card ≤ w := by
  classical
  obtain ⟨m, T, hT, bag, hb, he, hc⟩ := h
  obtain ⟨u, hu, i, hui, hi⟩ :=
    CodexW79048.find_bag H U hU m (Fin m) (Fintype.card_fin m) T hT bag
      (fun u _ => hc u) (fun u _ v _ huv => he u v huv)
  refine ⟨u, hu, ?_⟩
  have hsub : U.filter (fun x => H.Adj u x) ⊆ (bag i).erase u := by
    intro v hv
    obtain ⟨hvU, huv⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_erase.mpr ⟨huv.ne.symm, hi v hvU huv⟩
  have hle := Finset.card_le_card hsub
  have hcard := Finset.card_erase_add_one hui
  have hbound := hb i
  omega

lemma edge_bound_of_degenerate {n : ℕ} (H : SimpleGraph (Fin n)) (w : ℕ)
    (hd : ∀ U : Finset (Fin n), U.Nonempty → ∃ u ∈ U, (U.filter (fun x => H.Adj u x)).card ≤ w) :
    (∑ e : Sym2 (Fin n), if e ∈ H.edgeSet then (1 : ℝ) else 0)
      ≤ (n.choose 2 : ℝ) - ((n - w).choose 2 : ℝ) := by
  classical
  have step (S : Finset (Fin n)) (u : Fin n) :
      (((insert u S).sym2).filter (fun e => e ∈ H.edgeSet)).card ≤
        (S.sym2.filter (fun e => e ∈ H.edgeSet)).card +
          ((insert u S).filter (fun x => H.Adj u x)).card := by
    rw [Finset.sym2_insert, Finset.filter_union, Finset.filter_image]
    simp only [SimpleGraph.mem_edgeSet]
    calc
      _ ≤ (((insert u S).filter (fun x => H.Adj u x)).image
          (fun x => Sym2.mk u x)).card +
          (S.sym2.filter (fun e => e ∈ H.edgeSet)).card := Finset.card_union_le _ _
      _ ≤ _ := by have := Finset.card_image_le (s := (insert u S).filter (fun x => H.Adj u x))
                            (f := fun x => Sym2.mk u x)
                  omega
  have bound (U : Finset (Fin n)) :
      (U.sym2.filter (fun e => e ∈ H.edgeSet)).card + (U.card - w).choose 2 ≤
        U.card.choose 2 := by
    refine Finset.strongInductionOn U ?_
    intro U ih
    by_cases hU : U.Nonempty
    · obtain ⟨u, hu, hdeg⟩ := hd U hU
      have hind := ih (U.erase u) (Finset.erase_ssubset hu)
      have hstep := step (U.erase u) u
      rw [Finset.insert_erase hu] at hstep
      have hc : U.card = (U.erase u).card + 1 := (Finset.card_erase_add_one hu).symm
      have hnbr : (U.filter (fun x => H.Adj u x)).card ≤ (U.erase u).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨hxU, hux⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨fun he => H.irrefl (he ▸ hux), hxU⟩
      have hchoose : U.card.choose 2 = (U.erase u).card + (U.erase u).card.choose 2 := by
        rw [hc]
        simpa using Nat.choose_succ_succ (U.erase u).card 1
      by_cases hw : w ≤ (U.erase u).card
      · have hsub : U.card - w = ((U.erase u).card - w) + 1 := by omega
        have hchoose' : (U.card - w).choose 2 =
            ((U.erase u).card - w) + ((U.erase u).card - w).choose 2 := by
          rw [hsub]
          simpa using Nat.choose_succ_succ ((U.erase u).card - w) 1
        omega
      · have hzero : (U.card - w).choose 2 = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        omega
    · have hempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      simp [hempty]
  have hb := bound (Finset.univ : Finset (Fin n))
  simp only [Finset.sym2_univ, Finset.card_univ, Fintype.card_fin] at hb
  have hb' :
      (((Finset.univ : Finset (Sym2 (Fin n))).filter (fun e => e ∈ H.edgeSet)).card : ℝ) +
        ((n - w).choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := by
    exact_mod_cast hb
  have hsum : (∑ e : Sym2 (Fin n), if e ∈ H.edgeSet then (1 : ℝ) else 0) =
      (((Finset.univ : Finset (Sym2 (Fin n))).filter (fun e => e ∈ H.edgeSet)).card : ℝ) := by
    simp
  rw [hsum]
  linarith

lemma edge_bound {n : ℕ} (H : SimpleGraph (Fin n)) (w : ℕ) (h : HasTreewidthAtMost H w) :
    (∑ e : Sym2 (Fin n), if e ∈ H.edgeSet then (1 : ℝ) else 0)
      ≤ (n.choose 2 : ℝ) - ((n - w).choose 2 : ℝ) :=
  edge_bound_of_degenerate H w (tw_degenerate H w h)

lemma part1b (n w : ℕ) (p : ℝ) (h : CanRetain (⊤ : SimpleGraph (Fin n)) w p) :
    p ≤ worstCaseRetention n w := by
  classical
  rcases h with ⟨hp, μ, hμ0, hμ1, hgood, hret⟩
  by_cases hC : (n.choose 2 : ℝ) = 0
  · simpa [worstCaseRetention, hC] using hp.2
  have hCpos : 0 < (n.choose 2 : ℝ) :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hC)
  have hcount : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  have havg : (n.choose 2 : ℝ) * p ≤
      (n.choose 2 : ℝ) - ((n - w).choose 2 : ℝ) := by
    calc
      (n.choose 2 : ℝ) * p =
          ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, p := by
        simp only [Finset.sum_const, hcount, nsmul_eq_mul]
      _ ≤ ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
          ∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0 := by
        apply Finset.sum_le_sum
        intro e he
        exact hret e (SimpleGraph.mem_edgeFinset.mp he)
      _ = ∑ H : SimpleGraph (Fin n),
          ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
            if e ∈ H.edgeSet then μ H else 0 := Finset.sum_comm
      _ ≤ ∑ H : SimpleGraph (Fin n),
          μ H * ((n.choose 2 : ℝ) - ((n - w).choose 2 : ℝ)) := by
        apply Finset.sum_le_sum
        intro H hH
        by_cases hz : μ H = 0
        · simp [hz]
        calc
          (∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
              if e ∈ H.edgeSet then μ H else 0) ≤
              ∑ e : Sym2 (Fin n), if e ∈ H.edgeSet then μ H else 0 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro e he hne
            exact ite_nonneg (hμ0 H) (le_refl 0)
          _ = μ H * (∑ e : Sym2 (Fin n), if e ∈ H.edgeSet then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e he
            split_ifs <;> simp
          _ ≤ μ H * ((n.choose 2 : ℝ) - ((n - w).choose 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (edge_bound H w (hgood H hz).2) (hμ0 H)
      _ = (n.choose 2 : ℝ) - ((n - w).choose 2 : ℝ) := by
        rw [← Finset.sum_mul, hμ1, one_mul]
  unfold worstCaseRetention
  apply (mul_le_mul_iff_right₀ hCpos).mp
  calc
    (n.choose 2 : ℝ) * p ≤ (n.choose 2 : ℝ) - ((n - w).choose 2 : ℝ) := havg
    _ = (n.choose 2 : ℝ) * (1 - ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ)) := by
      field_simp


lemma sep_lemma {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] (x : ι → κ → ℝ)
    (E : Set κ) (p : ℝ)
    (h : ∀ c : κ → ℝ, (∀ e, 0 ≤ c e) → (∀ e ∉ E, c e = 0) → ∑ e, c e = 1 →
      ∃ i, p ≤ ∑ e, c e * x i e) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∀ e ∈ E, p ≤ ∑ i, lam i * x i e := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun lam => ∑ i, lam i • x i
      map_add' := by
        intro a b
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        simp [Finset.smul_sum, smul_smul] }
  let A : Set (κ → ℝ) := L '' stdSimplex ℝ ι
  let B : Set (κ → ℝ) := {y | ∀ e ∈ E, p ≤ y e}
  have hAc : Convex ℝ A := (convex_stdSimplex ℝ ι).linear_image L
  have hL : Continuous L := by
    change Continuous (fun lam : ι → ℝ => ∑ i, lam i • x i)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hAk : IsCompact A := (isCompact_stdSimplex ℝ ι).image hL
  have hBc : Convex ℝ B := by
    intro a ha b hb s t hs ht hst e he
    change p ≤ s * a e + t * b e
    have hsa := mul_le_mul_of_nonneg_left (ha e he) hs
    have htb := mul_le_mul_of_nonneg_left (hb e he) ht
    calc
      p = s * p + t * p := by rw [← add_mul, hst, one_mul]
      _ ≤ s * a e + t * b e := add_le_add hsa htb
  have hBk : IsClosed B := by
    have hB : B = ⋂ e ∈ E, {y : κ → ℝ | p ≤ y e} := by
      ext y
      simp [B]
    rw [hB]
    exact isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply e)
  have hxA (i : ι) : x i ∈ A := by
    refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
    simp [L, Pi.single_apply]
  by_contra hn
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro y ⟨lam, hlam, rfl⟩ hy
    apply hn
    refine ⟨lam, hlam.1, hlam.2, ?_⟩
    intro e he
    simpa [L, Finset.sum_apply] using hy e he
  obtain ⟨f, u, v, hAf, huv, hBf⟩ :=
    geometric_hahn_banach_compact_closed hAc hAk hBc hBk hd
  let c : κ → ℝ := fun e => f (Pi.single e 1)
  have hf (y : κ → ℝ) : f y = ∑ e, c e * y e := by
    calc
      f y = f (∑ e, y e • Pi.single e 1) := congrArg f (pi_eq_sum_univ' y)
      _ = ∑ e, c e * y e := by simp [map_sum, c, mul_comm]
  let b : κ → ℝ := fun _ => p
  have hb : b ∈ B := fun _ _ => le_rfl
  have hvb : v < f b := hBf b hb
  have hray (e : κ) (t : ℝ) (ht : 0 ≤ t ∨ e ∉ E) :
      v < f b + t * c e := by
    have hmem : b + t • Pi.single e 1 ∈ B := by
      intro d hd
      change p ≤ p + t * (Pi.single e 1 : κ → ℝ) d
      by_cases hed : e = d
      · subst d
        have ht' : 0 ≤ t := ht.resolve_right (not_not.mpr hd)
        simpa using ht'
      · simp [Pi.single_apply, hed]
    simpa [map_add, map_smul, c] using hBf _ hmem
  have hc : ∀ e, 0 ≤ c e := by
    intro e
    by_contra hce
    have hneg : c e < 0 := lt_of_not_ge hce
    have hne : c e ≠ 0 := ne_of_lt hneg
    have ht : 0 ≤ (v - f b - 1) / c e :=
      div_nonneg_of_nonpos (by linarith) hneg.le
    have hh := hray e ((v - f b - 1) / c e) (Or.inl ht)
    rw [div_mul_cancel₀ _ hne] at hh
    linarith
  have hcE : ∀ e ∉ E, c e = 0 := by
    intro e he
    by_contra hne
    have hh := hray e ((v - f b - 1) / c e) (Or.inr he)
    rw [div_mul_cancel₀ _ hne] at hh
    linarith
  let s : ℝ := ∑ e, c e
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun e _ => hc e
  have hs : 0 < s := by
    by_contra hns
    have hz : s = 0 := le_antisymm (le_of_not_gt hns) hs0
    have hcz : ∀ e, c e = 0 := by
      intro e
      have hle : c e ≤ s := Finset.single_le_sum (fun d _ => hc d) (Finset.mem_univ e)
      exact le_antisymm (hz ▸ hle) (hc e)
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := hAf (x i) (hxA i)
    simp only [hf, hcz, zero_mul, Finset.sum_const_zero] at hi hvb
    linarith
  have hsum : ∑ e, c e / s = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hs)
  obtain ⟨i, hi⟩ := h (fun e => c e / s)
    (fun e => div_nonneg (hc e) hs.le)
    (fun e he => by rw [hcE e he, zero_div]) hsum
  have hi' : p * s ≤ f (x i) := by
    have heq : (∑ e, c e / s * x i e) = (∑ e, c e * x i e) / s := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [heq] at hi
    rw [hf]
    exact (le_div_iff₀ hs).mp hi
  have hfb : f b = p * s := by
    rw [hf]
    simp [b, s, Finset.mul_sum, mul_comm]
  have hia := hAf (x i) (hxA i)
  rw [hfb] at hvb
  linarith

lemma part2_forward {n : ℕ} (w : ℕ) (G : SimpleGraph (Fin n)) (p : ℝ) (h : CanRetain G w p)
    (weights : Sym2 (Fin n) → ℝ) (hw : IsEdgeDistribution G weights) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧ p ≤ edgeMass H weights := by
  classical
  unfold CanRetain at h
  obtain ⟨_, μ, hμ0, hμ1, hgood, hret⟩ := h
  obtain ⟨hc0, hcoff, hc1⟩ := hw
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hswap : ∑ H, μ H * edgeMass H weights
      = ∑ e, weights e * ∑ H, (if e ∈ H.edgeSet then μ H else 0) := by
    unfold edgeMass
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro H _
    by_cases he : e ∈ H.edgeSet
    · rw [if_pos he, if_pos he]; ring
    · rw [if_neg he, if_neg he]; ring
  have hge : p ≤ ∑ e, weights e * ∑ H, (if e ∈ H.edgeSet then μ H else 0) := by
    calc p = ∑ e, weights e * p := by rw [← Finset.sum_mul, hc1, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro e _
        by_cases he : e ∈ G.edgeSet
        · exact mul_le_mul_of_nonneg_left (hret e he) (hc0 e)
        · rw [hcoff e he, zero_mul, zero_mul]
  have hne : ∑ H, μ H ≠ 0 := by rw [hμ1]; exact one_ne_zero
  obtain ⟨H0, _, hH0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hlt : ∑ H, μ H * edgeMass H weights < p := by
    calc ∑ H, μ H * edgeMass H weights < ∑ H, μ H * p := by
          apply Finset.sum_lt_sum
          · intro H _
            by_cases hH : μ H = 0
            · rw [hH, zero_mul, zero_mul]
            · obtain ⟨hHG, hHtw⟩ := hgood H hH
              exact mul_le_mul_of_nonneg_left (le_of_lt (hcon H hHG hHtw)) (hμ0 H)
          · refine ⟨H0, Finset.mem_univ _, ?_⟩
            obtain ⟨hHG, hHtw⟩ := hgood H0 hH0
            exact mul_lt_mul_of_pos_left (hcon H0 hHG hHtw)
              (lt_of_le_of_ne (hμ0 H0) (Ne.symm hH0))
      _ = p := by rw [← Finset.sum_mul, hμ1, one_mul]
  rw [hswap] at hlt
  exact absurd (lt_of_le_of_lt hge hlt) (lt_irrefl p)

lemma part2_reverse {n : ℕ} (w : ℕ) (G : SimpleGraph (Fin n)) (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ weights, IsEdgeDistribution G weights →
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧ p ≤ edgeMass H weights) :
    CanRetain G w p := by
  classical
  have hfin : Fintype {H : SimpleGraph (Fin n) // H ≤ G ∧ HasTreewidthAtMost H w} :=
    Subtype.fintype _
  have hne : Nonempty {H : SimpleGraph (Fin n) // H ≤ G ∧ HasTreewidthAtMost H w} :=
    ⟨⟨⊥, bot_le, tw_of_touch ⊥ w ∅ (by simp) (by intro u v huv; simp at huv)⟩⟩
  obtain ⟨lam, hlam0, hlam1, hlam⟩ :=
    sep_lemma (ι := {H : SimpleGraph (Fin n) // H ≤ G ∧ HasTreewidthAtMost H w})
      (κ := Sym2 (Fin n)) (fun H e => if e ∈ H.1.edgeSet then (1 : ℝ) else 0) G.edgeSet p
      (by
        intro c hc0 hcoff hc1
        obtain ⟨H, hHG, hHtw, hHp⟩ := h c ⟨hc0, hcoff, hc1⟩
        refine ⟨⟨H, hHG, hHtw⟩, ?_⟩
        refine le_trans hHp (le_of_eq ?_)
        unfold edgeMass
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ H.edgeSet
        · rw [if_pos he]
          show c e = c e * (if e ∈ H.edgeSet then (1 : ℝ) else 0)
          rw [if_pos he, mul_one]
        · rw [if_neg he]
          show (0 : ℝ) = c e * (if e ∈ H.edgeSet then (1 : ℝ) else 0)
          rw [if_neg he, mul_zero])
  refine canRetain_of_family G w p lam (fun i => i.1) hp hlam0 hlam1 (fun i _ => i.2) ?_
  intro e he
  refine le_trans (hlam e he) (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hei : e ∈ i.1.edgeSet
  · show lam i * (if e ∈ i.1.edgeSet then (1 : ℝ) else 0)
      = if e ∈ i.1.edgeSet then lam i else 0
    rw [if_pos hei, if_pos hei, mul_one]
  · show lam i * (if e ∈ i.1.edgeSet then (1 : ℝ) else 0)
      = if e ∈ i.1.edgeSet then lam i else 0
    rw [if_neg hei, if_neg hei, mul_zero]

end Sol91503

theorem OMA.solution : type_of% @OMA.S_mo_91503.main := by
  refine ⟨fun n w => ⟨fun G => Sol91503.part1a n w G, fun p h => Sol91503.part1b n w p h⟩, ?_⟩
  intro n w G p hp
  exact ⟨fun h weights hw => Sol91503.part2_forward w G p h weights hw,
    Sol91503.part2_reverse w G p hp⟩
