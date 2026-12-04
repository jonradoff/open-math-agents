import OMAStatements.S_mo_156501

namespace OMA.S_mo_156501.Pf

open OMA.S_mo_156501

lemma hc_zero {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    HasCommonInducedGraph G H 0 :=
  ⟨Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, fun i _ => i.elim0⟩

lemma hc_le_left {m n r : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (h : HasCommonInducedGraph G H r) : r ≤ m := by
  obtain ⟨g, -, -⟩ := h
  simpa using Fintype.card_le_of_embedding g

lemma hc_le_right {m n r : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (h : HasCommonInducedGraph G H r) : r ≤ n := by
  obtain ⟨-, g, -⟩ := h
  simpa using Fintype.card_le_of_embedding g

lemma le_lco {m n r : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (h : HasCommonInducedGraph G H r) : r ≤ largestCommonOrder G H := by
  classical
  unfold largestCommonOrder
  have hr : r ∈ (Finset.Iic (min m n)).filter (HasCommonInducedGraph G H) := by
    rw [Finset.mem_filter, Finset.mem_Iic]
    exact ⟨le_min (hc_le_left h) (hc_le_right h), h⟩
  exact Finset.le_sup (f := id) hr

lemma lco_le_min {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    largestCommonOrder G H ≤ min m n := by
  classical
  unfold largestCommonOrder
  apply Finset.sup_le
  intro b hb
  rw [Finset.mem_filter, Finset.mem_Iic] at hb
  exact hb.1

lemma lco_spec {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    HasCommonInducedGraph G H (largestCommonOrder G H) := by
  classical
  unfold largestCommonOrder
  apply Finset.sup_induction (p := HasCommonInducedGraph G H)
  · show HasCommonInducedGraph G H 0
    exact hc_zero G H
  · intro a₁ h₁ a₂ h₂
    rcases le_total a₁ a₂ with h | h
    · rw [sup_of_le_right h]; exact h₂
    · rw [sup_of_le_left h]; exact h₁
  · intro b hb
    exact (Finset.mem_filter.mp hb).2

lemma hc_symm {m n r : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (h : HasCommonInducedGraph G H r) : HasCommonInducedGraph H G r := by
  obtain ⟨g, h', hgh⟩ := h
  exact ⟨h', g, fun i j => (hgh i j).symm⟩

lemma lco_symm {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    largestCommonOrder G H = largestCommonOrder H G :=
  le_antisymm (le_lco (hc_symm (lco_spec G H))) (le_lco (hc_symm (lco_spec H G)))

lemma hc_iso {m m' n n' r : ℕ} {G : SimpleGraph (Fin m)} {G' : SimpleGraph (Fin m')}
    {H : SimpleGraph (Fin n)} {H' : SimpleGraph (Fin n')}
    (h : HasCommonInducedGraph G H r) (eG : G ≃g G') (eH : H ≃g H') :
    HasCommonInducedGraph G' H' r := by
  obtain ⟨g, h', hgh⟩ := h
  refine ⟨g.trans eG.toEquiv.toEmbedding, h'.trans eH.toEquiv.toEmbedding, fun i j => ?_⟩
  have e1 : G'.Adj (eG (g i)) (eG (g j)) ↔ G.Adj (g i) (g j) := eG.map_adj_iff
  have e2 : H'.Adj (eH (h' i)) (eH (h' j)) ↔ H.Adj (h' i) (h' j) := eH.map_adj_iff
  exact e1.trans ((hgh i j).trans e2.symm)

lemma lco_iso {m m' n n' : ℕ} {G : SimpleGraph (Fin m)} {G' : SimpleGraph (Fin m')}
    {H : SimpleGraph (Fin n)} {H' : SimpleGraph (Fin n')} (eG : G ≃g G') (eH : H ≃g H') :
    largestCommonOrder G H = largestCommonOrder G' H' :=
  le_antisymm (le_lco (hc_iso (lco_spec G H) eG eH))
    (le_lco (hc_iso (lco_spec G' H') eG.symm eH.symm))

lemma iso_card {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (e : G ≃g H) : m = n := by
  simpa using Fintype.card_congr e.toEquiv

lemma hc_of_fintype {α : Type*} [Fintype α] {m k : ℕ} {G : SimpleGraph (Fin m)}
    {J : SimpleGraph (Fin k)} (g : α ↪ Fin m) (j : α ↪ Fin k)
    (hadj : ∀ x y, G.Adj (g x) (g y) ↔ J.Adj (j x) (j y)) :
    HasCommonInducedGraph G J (Fintype.card α) := by
  let e := Fintype.equivFin α
  exact ⟨e.symm.toEmbedding.trans g, e.symm.toEmbedding.trans j, fun i i' => hadj _ _⟩

lemma overlap_aux {m n k a b : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (J : SimpleGraph (Fin k)) (hab : HasCommonInducedGraph G H a)
    (hbc : HasCommonInducedGraph H J b) :
    a + b ≤ largestCommonOrder G J + n := by
  classical
  obtain ⟨g1, h1, hgh1⟩ := hab
  obtain ⟨h2, j2, hhj2⟩ := hbc
  let A : Finset (Fin n) := Finset.univ.map h1
  let B : Finset (Fin n) := Finset.univ.map h2
  have hA : A.card = a := by simp [A]
  have hB : B.card = b := by simp [B]
  have hU : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
  have hUI := Finset.card_union_add_card_inter A B
  have hxA : ∀ x : (A ∩ B : Finset (Fin n)), ∃ i, h1 i = x.1 := fun x => by
    have hx := (Finset.mem_inter.mp x.2).1
    simpa [A] using hx
  have hxB : ∀ x : (A ∩ B : Finset (Fin n)), ∃ i, h2 i = x.1 := fun x => by
    have hx := (Finset.mem_inter.mp x.2).2
    simpa [B] using hx
  choose p1 hp1 using hxA
  choose p2 hp2 using hxB
  have inj1 : Function.Injective (fun x => g1 (p1 x)) := by
    intro x y hxy
    have h' : p1 x = p1 y := g1.injective hxy
    apply Subtype.ext
    rw [← hp1 x, ← hp1 y, h']
  have inj2 : Function.Injective (fun x => j2 (p2 x)) := by
    intro x y hxy
    have h' : p2 x = p2 y := j2.injective hxy
    apply Subtype.ext
    rw [← hp2 x, ← hp2 y, h']
  have key := hc_of_fintype (G := G) (J := J) ⟨fun x => g1 (p1 x), inj1⟩
    ⟨fun x => j2 (p2 x), inj2⟩ (fun x y => by
      show G.Adj (g1 (p1 x)) (g1 (p1 y)) ↔ J.Adj (j2 (p2 x)) (j2 (p2 y))
      rw [hgh1, hp1, hp1, ← hp2 x, ← hp2 y]
      exact hhj2 _ _)
  have hle := le_lco key
  rw [Fintype.card_coe] at hle
  omega

lemma gd_nonneg {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    0 ≤ graphDistance G H := by
  unfold graphDistance
  split_ifs with h0
  · exact le_refl 0
  · have hpos : 0 < max m n := Nat.pos_of_ne_zero h0
    have hM : (0 : ℝ) < ((max m n : ℕ) : ℝ) := by exact_mod_cast hpos
    have hL : ((largestCommonOrder G H : ℕ) : ℝ) ≤ ((max m n : ℕ) : ℝ) := by
      have := lco_le_min G H
      exact_mod_cast this.trans (min_le_max)
    push_cast at hM hL
    have : (largestCommonOrder G H : ℝ) / (max (m : ℝ) (n : ℝ)) ≤ 1 :=
      (div_le_one hM).mpr hL
    linarith

lemma gd_le_one {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    graphDistance G H ≤ 1 := by
  unfold graphDistance
  split_ifs with h0
  · exact zero_le_one
  · have : 0 ≤ (largestCommonOrder G H : ℝ) / (max (m : ℝ) (n : ℝ)) := by positivity
    linarith

lemma gd_symm {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    graphDistance G H = graphDistance H G := by
  unfold graphDistance
  rw [lco_symm G H, max_comm m n, max_comm (m : ℝ) (n : ℝ)]

lemma gd_zero_iff {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    graphDistance G H = 0 ↔ Nonempty (G ≃g H) := by
  unfold graphDistance
  split_ifs with h0
  · simp only [true_iff]
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm
    subst hn
    exact ⟨⟨Equiv.refl _, fun {a} => a.elim0⟩⟩
  · have hpos : 0 < max m n := Nat.pos_of_ne_zero h0
    have hM : (0 : ℝ) < ((max m n : ℕ) : ℝ) := by exact_mod_cast hpos
    push_cast at hM
    constructor
    · intro hd
      have h1 : (largestCommonOrder G H : ℝ) / (max (m : ℝ) (n : ℝ)) = 1 := by linarith
      rw [div_eq_one_iff_eq hM.ne'] at h1
      have hL : largestCommonOrder G H = max m n := by
        have : ((largestCommonOrder G H : ℕ) : ℝ) = ((max m n : ℕ) : ℝ) := by
          push_cast; exact h1
        exact_mod_cast this
      have hle := lco_le_min G H
      have hmn : m = n := by omega
      have hLm : largestCommonOrder G H = m := by omega
      have hLn : largestCommonOrder G H = n := by omega
      obtain ⟨g, h, hgh⟩ := lco_spec G H
      have hg : Function.Bijective g := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨g.injective, by simp [hLm]⟩
      have hh : Function.Bijective h := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨h.injective, by simp [hLn]⟩
      refine ⟨⟨(Equiv.ofBijective g hg).symm.trans (Equiv.ofBijective h hh), ?_⟩⟩
      intro a b
      obtain ⟨i, rfl⟩ := hg.2 a
      obtain ⟨j, rfl⟩ := hg.2 b
      simp only [Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_apply]
      exact (hgh i j).symm
    · rintro ⟨e⟩
      have hmn := iso_card e
      subst hmn
      have hc : HasCommonInducedGraph G H m :=
        ⟨Function.Embedding.refl _, e.toEquiv.toEmbedding, fun i j => e.map_adj_iff.symm⟩
      have h1 := le_lco hc
      have h2 := lco_le_min G H
      have hL : largestCommonOrder G H = m := by
        rw [min_self] at h2
        omega
      have hm0 : (m : ℝ) ≠ 0 := by
        have : m ≠ 0 := by
          rw [max_self] at h0
          exact h0
        exact_mod_cast this
      rw [hL, max_self, div_self hm0, sub_self]

lemma tri_caseA (a b c n M3 : ℝ) (hn : 0 < n) (hM3 : 0 < M3) (hM3n : M3 ≤ n)
    (hc : 0 ≤ c) (habc : a + b ≤ c + n) : a / n + b / n ≤ 1 + c / M3 := by
  have h1 : (a + b) / n ≤ (c + n) / n := by gcongr
  have h2 : c / n ≤ c / M3 := by gcongr
  have h3 : (c + n) / n = c / n + 1 := by
    rw [add_div, div_self hn.ne']
  rw [← add_div]
  linarith

lemma tri_caseB (a b c n m M2 : ℝ) (hm : 0 < m) (hM2 : 0 < M2) (hM2m : M2 ≤ m)
    (hnM2 : n ≤ M2) (hbM2 : b ≤ M2) (habc : a + b ≤ c + n) :
    a / m + b / M2 ≤ 1 + c / m := by
  have h1 : b / M2 ≤ (b + m - n) / m := by
    rw [div_le_div_iff₀ hM2 hm]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbM2) (sub_nonneg.mpr hM2m),
      mul_nonneg (sub_nonneg.mpr hnM2) hM2.le]
  have h2 : (a + (b + m - n)) / m ≤ (c + m) / m := by
    gcongr ?_ / _
    linarith
  have h3 : (c + m) / m = 1 + c / m := by
    rw [add_div, div_self hm.ne']
    ring
  have h4 : a / m + (b + m - n) / m = (a + (b + m - n)) / m := by
    rw [add_div]
  linarith

lemma tri_main (m n k a b c : ℕ) (ha : a ≤ min m n) (hb : b ≤ min n k) (_hc : c ≤ min m k)
    (habc : a + b ≤ c + n) (h1 : max m n ≠ 0) (h2 : max n k ≠ 0) (h3 : max m k ≠ 0) :
    1 - (c : ℝ) / max (m : ℝ) (k : ℝ) ≤
      (1 - (a : ℝ) / max (m : ℝ) (n : ℝ)) + (1 - (b : ℝ) / max (n : ℝ) (k : ℝ)) := by
  have hM1 : (0 : ℝ) < max (m : ℝ) (n : ℝ) := by
    have : (0 : ℝ) < ((max m n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h1
    push_cast at this; exact this
  have hM2 : (0 : ℝ) < max (n : ℝ) (k : ℝ) := by
    have : (0 : ℝ) < ((max n k : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h2
    push_cast at this; exact this
  have hM3 : (0 : ℝ) < max (m : ℝ) (k : ℝ) := by
    have : (0 : ℝ) < ((max m k : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h3
    push_cast at this; exact this
  have ha1 : (a : ℝ) ≤ m := by exact_mod_cast ha.trans (min_le_left _ _)
  have ha2 : (a : ℝ) ≤ n := by exact_mod_cast ha.trans (min_le_right _ _)
  have hb1 : (b : ℝ) ≤ n := by exact_mod_cast hb.trans (min_le_left _ _)
  have hb2 : (b : ℝ) ≤ k := by exact_mod_cast hb.trans (min_le_right _ _)
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have habc' : (a : ℝ) + b ≤ c + n := by exact_mod_cast habc
  suffices hs : (a : ℝ) / max (m : ℝ) (n : ℝ) + (b : ℝ) / max (n : ℝ) (k : ℝ) ≤
      1 + (c : ℝ) / max (m : ℝ) (k : ℝ) by linarith
  rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
  · rcases le_total (k : ℝ) (n : ℝ) with hkn | hnk
    · -- n is the largest
      rw [max_eq_right hmn, max_eq_left hkn] at *
      exact tri_caseA a b c n _ hM1 hM3 (max_le hmn hkn) hc0 habc'
    · -- k is the largest
      have hmk : (m : ℝ) ≤ k := hmn.trans hnk
      rw [max_eq_right hnk, max_eq_right hmk] at *
      have := tri_caseB b a c n k (max (m : ℝ) (n : ℝ)) (by linarith) hM1
        (max_le hmk hnk) (le_max_right _ _) (ha2.trans (le_max_right _ _)) (by linarith)
      linarith
  · rcases le_total (k : ℝ) (m : ℝ) with hkm | hmk
    · -- m is the largest
      rw [max_eq_left hnm, max_eq_left hkm] at *
      exact tri_caseB a b c n m (max (n : ℝ) (k : ℝ)) (by linarith) hM2
        (max_le hnm hkm) (le_max_left _ _) (hb1.trans (le_max_left _ _)) habc'
    · -- k is the largest
      have hnk : (n : ℝ) ≤ k := hnm.trans hmk
      rw [max_eq_right hnk, max_eq_right hmk] at *
      have := tri_caseB b a c n k (max (m : ℝ) (n : ℝ)) (by linarith) hM1
        (max_le hmk hnk) (le_max_right _ _) (ha2.trans (le_max_right _ _)) (by linarith)
      linarith

lemma gd_tri {m n k : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (J : SimpleGraph (Fin k)) :
    graphDistance G J ≤ graphDistance G H + graphDistance H J := by
  have n1 := gd_nonneg G H
  have n2 := gd_nonneg H J
  have ha := lco_le_min G H
  have hb := lco_le_min H J
  have hc := lco_le_min G J
  have habc := overlap_aux G H J (lco_spec G H) (lco_spec H J)
  by_cases h3 : max m k = 0
  · have : graphDistance G J = 0 := by
      unfold graphDistance
      rw [if_pos h3]
    linarith
  by_cases h1 : max m n = 0
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    have hc0 : largestCommonOrder G J = 0 := by omega
    have hb0 : largestCommonOrder H J = 0 := by omega
    have hnk : ¬ max n k = 0 := by omega
    have e1 : graphDistance G J = 1 := by
      unfold graphDistance
      rw [if_neg h3, hc0]
      simp
    have e2 : graphDistance H J = 1 := by
      unfold graphDistance
      rw [if_neg hnk, hb0]
      simp
    linarith
  by_cases h2 : max n k = 0
  · have hn : n = 0 := by omega
    have hk : k = 0 := by omega
    have hc0 : largestCommonOrder G J = 0 := by omega
    have ha0 : largestCommonOrder G H = 0 := by omega
    have e1 : graphDistance G J = 1 := by
      unfold graphDistance
      rw [if_neg h3, hc0]
      simp
    have e2 : graphDistance G H = 1 := by
      unfold graphDistance
      rw [if_neg h1, ha0]
      simp
    linarith
  unfold graphDistance
  rw [if_neg h1, if_neg h2, if_neg h3]
  exact tri_main m n k _ _ _ ha hb hc habc h1 h2 h3

lemma gd_iso {m m' n n' : ℕ} (G : SimpleGraph (Fin m)) (G' : SimpleGraph (Fin m'))
    (H : SimpleGraph (Fin n)) (H' : SimpleGraph (Fin n')) (eG : G ≃g G') (eH : H ≃g H') :
    graphDistance G H = graphDistance G' H' := by
  have hm := iso_card eG
  have hn := iso_card eH
  subst hm
  subst hn
  unfold graphDistance
  rw [lco_iso eG eH]

lemma no_natural (n : ℕ) (hn : 2 ≤ n) : ¬ HasNaturalIsoChoice n := by
  rintro ⟨choose, hchoose⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let b : (⊥ : SimpleGraph (Fin n)) ≃g ⊥ :=
    ⟨Equiv.swap i0 i1, by intro u v; simp⟩
  let w : Nonempty ((⊥ : SimpleGraph (Fin n)) ≃g ⊥) := ⟨RelIso.refl _⟩
  let φ := choose ⊥ ⊥ w
  have key := hchoose ⊥ ⊥ w (RelIso.refl _) b (φ.symm i0)
  have e1 : φ ((RelIso.refl _ : (⊥ : SimpleGraph (Fin n)) ≃g ⊥) (φ.symm i0)) = i0 := by
    simp
  have e2 : b (φ (φ.symm i0)) = i1 := by
    simp [b]
  have : i0 = i1 := by
    have := key
    simp only [φ] at e1 e2
    rw [e1, e2] at this
    exact this
  have h01 := congrArg Fin.val this
  simp [i0, i1] at h01

end OMA.S_mo_156501.Pf

open OMA.S_mo_156501.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_156501.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n G H
    exact ⟨gd_nonneg G H, gd_le_one G H, gd_symm G H, gd_zero_iff G H⟩
  · intro m n k G H J
    exact gd_tri G H J
  · intro m m' n n' G G' H H' eG eH
    exact gd_iso G G' H H' eG eH
  · exact no_natural
