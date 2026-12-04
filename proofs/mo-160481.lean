import OMAStatements.S_mo_160481

open scoped BigOperators

namespace OMA.S_mo_160481.Pf
open OMA.S_mo_160481

/-! Part 1: the recursion `average` is the path expansion (any start graph). -/

namespace CodexW91408

lemma sum_cons {A : Type*} [Fintype A] (k : ℕ)
    (f : (Fin (k + 1) → A) → ℚ) :
    (∑ p, f p) = ∑ a, ∑ q : Fin k → A, f (Fin.cons a q) := by
  classical
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) => A)]
  exact Fintype.sum_prod_type _

lemma step {n : ℕ} (f : Edges n → ℚ) (t : ℕ) (G : Edges n) :
    average f (t + 1) G = ∑ H, transition G H * average f t H := by
  classical
  by_cases h : cycles G = ∅
  · have ha : average f t G = f G := by
      cases t <;> simp [average, h]
    simp [average, transition, h, ha]
  · simp only [average, h, ↓reduceIte, transition]
    have hc (H : Edges n) :
        (((cycles G).filter fun C => H = G \ C).card : ℚ) =
          ∑ C ∈ cycles G, if H = G \ C then (1 : ℚ) else 0 := by
      simp
    simp_rw [hc, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul, ite_div, div_eq_mul_inv, mul_comm]

lemma weight_cons {n t : ℕ} (G H : Edges n) (q : Fin (t + 1) → Edges n) :
    pathWeight G (Fin.cons H q) =
      if H = G then transition G (q 0) *
        (∏ i : Fin t, transition (q i.castSucc) (q i.succ)) else 0 := by
  classical
  by_cases h : H = G
  · subst H
    simp [pathWeight, Fin.prod_univ_succ]
  · simp [pathWeight, h]

end CodexW91408

theorem part1_gen {n : ℕ} (statistic : Edges n → ℚ) (t : ℕ) (G : Edges n) :
    average statistic t G =
      ∑ p : Fin (t + 1) → Edges n, pathWeight G p * statistic (p (Fin.last t)) := by
  classical
  induction t generalizing G with
  | zero =>
      rw [CodexW91408.sum_cons]
      simp [pathWeight, average]
  | succ t ih =>
      rw [CodexW91408.step]
      simp_rw [ih]
      rw [CodexW91408.sum_cons]
      simp_rw [CodexW91408.weight_cons]
      simp only [Fin.cons_last]
      simp only [ite_mul, zero_mul]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      simp [pathWeight, mul_ite, ite_mul, mul_assoc]

/-! Cycle structure. -/

theorem cycle_subset {n : ℕ} {G C : Edges n} (h : C ∈ cycles G) : C ⊆ G := by
  classical
  unfold cycles at h
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp h).1

namespace CodexW96916

theorem edge_eq {n : ℕ} (a b c d : Fin n) (h : edge a b = edge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d <;>
    simp [edge, min_def, max_def, hab, hcd] at h <;> aesop

theorem no_swap {k : ℕ} (hk : 3 ≤ k) (i j : Fin k)
    (h₁ : i = successor j) (h₂ : successor i = j) : False := by
  have hi := i.isLt
  have hj := j.isLt
  have e₁ := congrArg Fin.val h₁
  have e₂ := congrArg Fin.val h₂
  change i.val = (j.val + 1) % k at e₁
  change (i.val + 1) % k = j.val at e₂
  by_cases hi' : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hi'] at e₂
    have hj' : j.val + 1 ≤ k := by omega
    rcases lt_or_eq_of_le hj' with hj' | hj'
    · rw [Nat.mod_eq_of_lt hj'] at e₁
      omega
    · rw [hj', Nat.mod_self] at e₁
      omega
  · have hi' : i.val + 1 = k := by omega
    rw [hi', Nat.mod_self] at e₂
    have hj' : j.val + 1 < k := by omega
    rw [Nat.mod_eq_of_lt hj'] at e₁
    omega

end CodexW96916

theorem cycle_card {n : ℕ} {G C : Edges n} (h : C ∈ cycles G) : 3 ≤ C.card := by
  classical
  unfold cycles at h
  obtain ⟨k, hk, c, hc, rfl⟩ := (Finset.mem_filter.mp h).2
  have hinj : Function.Injective (fun i => edge (c i) (c (successor i))) := by
    intro i j hij
    rcases CodexW96916.edge_eq _ _ _ _ hij with he | he
    · exact hc he.1
    · exact False.elim (CodexW96916.no_swap hk i j (hc he.1) (hc he.2))
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] using hk

namespace CodexW90318

theorem step_val {k : ℕ} (i : Fin k) :
    (successor i).val = if i.val + 1 < k then i.val + 1 else 0 := by
  unfold successor
  dsimp
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hi : i.val + 1 = k := by omega
    simp [hi]

theorem step_inj {k : ℕ} : Function.Injective (@successor k) := by
  intro i j h
  have hv := congrArg Fin.val h
  rw [step_val, step_val] at hv
  split_ifs at hv <;> apply Fin.ext <;> omega

theorem step_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : successor i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [step_val] at hv
  split_ifs at hv <;> omega

theorem step_twice {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    successor (successor i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  have h1 := step_val i
  have h2 := step_val (successor i)
  split_ifs at h1 h2 <;> omega

theorem ends {n : ℕ} (a b v : Fin n) :
    ((edge a b).1 = v ∨ (edge a b).2 = v) ↔ a = v ∨ b = v := by
  simp only [edge, min_def, max_def]
  split_ifs <;> tauto

theorem edge_eq {n : ℕ} (a b c d : Fin n) (h : edge a b = edge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [edge, min_def, max_def] at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

theorem edge_inj {n k : ℕ} (hk : 3 ≤ k) (c : Fin k → Fin n)
    (hc : Function.Injective c) :
    Function.Injective (fun i => edge (c i) (c (successor i))) := by
  intro i j h
  rcases edge_eq _ _ _ _ h with h | h
  · exact hc h.1
  · have h1 := hc h.1
    have h2 := hc h.2
    have ht : successor (successor j) = j := by rw [← h1, h2]
    exact False.elim (step_twice hk j ht)

end CodexW90318

theorem cycle_degree_even {n : ℕ} {G C : Edges n} (h : C ∈ cycles G) (v : Fin n) :
    Even (degree C v) := by
  classical
  obtain ⟨k, hk, c, hc, rfl⟩ := (Finset.mem_filter.mp h).2
  unfold degree
  rw [Finset.filter_image]
  simp only [CodexW90318.ends]
  rw [Finset.card_image_of_injective _ (CodexW90318.edge_inj hk c hc)]
  rw [Finset.filter_or]
  have hd : Disjoint
      (Finset.univ.filter fun i => c i = v)
      (Finset.univ.filter fun i => c (successor i) = v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact CodexW90318.step_ne hk i (hc (hj'.trans hi'.symm))
  rw [Finset.card_union_of_disjoint hd]
  have he : (Finset.univ.filter fun i => c (successor i) = v).card =
      (Finset.univ.filter fun i => c i = v).card := by
    apply Finset.card_bij (fun i _ => successor i)
    · intro i hi
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
    · intro i hi j hj hij
      exact CodexW90318.step_inj hij
    · intro j hj
      obtain ⟨i, rfl⟩ := (Finite.surjective_of_injective CodexW90318.step_inj) j
      exact ⟨i, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj, rfl⟩
  rw [he]
  exact ⟨_, rfl⟩

theorem card_complete (n : ℕ) : (complete n).card = n.choose 2 := by
  simpa [complete] using
    (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))

theorem degree_complete {n : ℕ} (v : Fin n) : degree (complete n) v = n - 1 := by
  classical
  have h : (complete n).filter (fun e => e.1 = v ∨ e.2 = v) =
      (Finset.univ.erase v).image (fun w => edge v w) := by
    ext ⟨a, b⟩
    simp only [complete, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase, ne_eq, and_true]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · refine ⟨b, (ne_of_lt hab).symm, ?_⟩
        simp [edge, min_eq_left hab.le, max_eq_right hab.le]
      · refine ⟨a, ne_of_lt hab, ?_⟩
        simp [edge, min_eq_right hab.le, max_eq_left hab.le]
    · rintro ⟨w, hw, hwe⟩
      simp only [edge, Prod.mk.injEq] at hwe
      obtain ⟨h1, h2⟩ := hwe
      rcases lt_or_gt_of_ne hw with hlt | hlt
      · rw [min_eq_right hlt.le] at h1
        rw [max_eq_left hlt.le] at h2
        subst h1
        subst h2
        exact ⟨hlt, Or.inr rfl⟩
      · rw [min_eq_left hlt.le] at h1
        rw [max_eq_right hlt.le] at h2
        subst h1
        subst h2
        exact ⟨hlt, Or.inl rfl⟩
  unfold degree
  rw [h, Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  intro x hx y hy hxy
  have hx' : x ≠ v := (Finset.mem_erase.mp hx).1
  have hy' : y ≠ v := (Finset.mem_erase.mp hy).1
  simp only [edge, Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  rcases lt_or_gt_of_ne hx' with hxl | hxl <;> rcases lt_or_gt_of_ne hy' with hyl | hyl
  · rw [min_eq_right hxl.le, min_eq_right hyl.le] at h1
    exact h1
  · rw [min_eq_right hxl.le, min_eq_left hyl.le] at h1
    exact absurd h1 hx'
  · rw [min_eq_left hxl.le, min_eq_right hyl.le] at h1
    exact absurd h1.symm hy'
  · rw [max_eq_right hxl.le, max_eq_right hyl.le] at h2
    exact h2

theorem degree_sdiff {n : ℕ} {G C : Edges n} (h : C ∈ cycles G) (v : Fin n) :
    degree (G \ C) v % 2 = degree G v % 2 := by
  have hsub := cycle_subset h
  have hev := cycle_degree_even h v
  have hsplit : degree G v = degree (G \ C) v + degree C v := by
    unfold degree
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      rw [← Finset.filter_union, Finset.sdiff_union_of_subset hsub]
    · exact Finset.disjoint_filter_filter Finset.sdiff_disjoint
  obtain ⟨k, hk⟩ := hev
  omega

/-! The simple graph of an edge set. -/

def SG {n : ℕ} (H : Edges n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => edge u v ∈ H)

theorem edge_comm {n : ℕ} (a b : Fin n) : edge a b = edge b a := by
  unfold edge
  rw [min_comm, max_comm]

theorem reach_iff {n : ℕ} (H : Edges n) (a b : Fin n) :
    reachable H a b ↔ (SG H).Reachable a b := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  unfold reachable
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b' c' _ hbc ih =>
      by_cases hne : b' = c'
      · subst hne
        exact ih
      · exact ih.tail (by simp [SG, SimpleGraph.fromRel_adj, hne, hbc])
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b' c' _ hbc ih =>
      simp only [SG, SimpleGraph.fromRel_adj] at hbc
      rcases hbc.2 with h1 | h1
      · exact ih.tail h1
      · exact ih.tail (by rw [edge_comm]; exact h1)

theorem successor_eq {m : ℕ} (i : Fin (m + 2)) : successor i = i + 1 := by
  ext
  simp [successor, Fin.val_add]

theorem acyclic_of {n : ℕ} (H : Edges n) (h : cycles H = ∅) : (SG H).IsAcyclic := by
  classical
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph]
  intro k hk hcont
  obtain ⟨f⟩ := hcont
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hadj : ∀ i : Fin (m + 2), (SG H).Adj (f i) (f (successor i)) := by
    intro i
    have hc : (SimpleGraph.cycleGraph (m + 2)).Adj i (successor i) := by
      rw [SimpleGraph.cycleGraph_adj, successor_eq]
      right
      simp
    exact f.toHom.map_adj hc
  have hmem : (Finset.univ.image fun i : Fin (m + 2) => edge (f i) (f (successor i))) ∈
      cycles H := by
    unfold cycles
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, m + 2, hk, fun i => f i, f.injective, rfl⟩
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨i, -, rfl⟩ := he
    have := hadj i
    simp only [SG, SimpleGraph.fromRel_adj] at this
    rcases this.2 with h1 | h1
    · exact h1
    · rw [edge_comm]
      exact h1
  rw [h] at hmem
  simp at hmem

open Classical in
theorem forest_count {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic)
    (E : Finset (Sym2 (Fin n))) (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) :
    E.card + (Finset.univ.filter (fun v : Fin n => ∀ w, G.Reachable v w → v ≤ w)).card = n := by
  classical
  have hdeg (c : G.ConnectedComponent) (v : c) :
      c.toSimpleGraph.degree v = G.degree v := by
    rw [← SimpleGraph.card_neighborSet_eq_degree,
      ← SimpleGraph.card_neighborSet_eq_degree]
    apply Fintype.card_congr
    exact
      { toFun := fun w => ⟨w.val.val, w.property⟩
        invFun := fun w =>
          ⟨⟨w.val, c.mem_supp_of_adj_mem_supp v.property w.property⟩, w.property⟩
        left_inv := fun w => rfl
        right_inv := fun w => rfl }
  have hc (c : G.ConnectedComponent) :
      (∑ v : c, G.degree v) + 2 = 2 * Fintype.card c := by
    have ht := (hG.isTree_connectedComponent c).card_edgeFinset
    have hd := c.toSimpleGraph.sum_degrees_eq_twice_card_edges
    simp_rw [hdeg] at hd
    omega
  have hv : (∑ c : G.ConnectedComponent, Fintype.card c) = n := by
    have h := Fintype.sum_fiberwise G.connectedComponentMk (fun _ => (1 : ℕ))
    calc
      _ = ∑ c : G.ConnectedComponent, ∑ _v : c, (1 : ℕ) := by simp
      _ = ∑ _v : Fin n, (1 : ℕ) := h
      _ = n := by simp
  have hd : (∑ c : G.ConnectedComponent, ∑ v : c, G.degree v) =
      ∑ v, G.degree v := by
    exact Fintype.sum_fiberwise G.connectedComponentMk (fun v => G.degree v)
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset G.ConnectedComponent))
    rfl (fun c _ => hc c)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Finset.mul_sum, hv, hd] at hs
  have he : E = G.edgeFinset := by
    ext e
    exact (hE e).trans SimpleGraph.mem_edgeFinset.symm
  have hg := G.sum_degrees_eq_twice_card_edges
  rw [← he] at hg
  have hr : (Finset.univ.filter (fun v : Fin n => ∀ w, G.Reachable v w → v ≤ w)).card =
      Fintype.card G.ConnectedComponent := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun v _ => G.connectedComponentMk v)
    · intro v hv
      exact Finset.mem_univ _
    · intro v hv w hw heq
      have hv' := (Finset.mem_filter.mp hv).2
      have hw' := (Finset.mem_filter.mp hw).2
      have hr := SimpleGraph.ConnectedComponent.exact heq
      exact le_antisymm (hv' w hr) (hw' v hr.symm)
    · intro c _
      let S := c.supp.toFinset
      have hn : S.Nonempty := by
        obtain ⟨v, hv⟩ := c.nonempty_supp
        exact ⟨v, Set.mem_toFinset.mpr hv⟩
      let v := S.min' hn
      have hvc : v ∈ c.supp := Set.mem_toFinset.mp (Finset.min'_mem S hn)
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hvc⟩
      intro w hw
      apply Finset.min'_le
      apply Set.mem_toFinset.mpr
      change G.connectedComponentMk w = c
      exact (SimpleGraph.ConnectedComponent.sound hw).symm.trans hvc
  omega

theorem edges_card {n : ℕ} (H : Edges n) (hH : H ⊆ complete n) :
    ∃ E : Finset (Sym2 (Fin n)), (∀ e, e ∈ E ↔ e ∈ (SG H).edgeSet) ∧ E.card = H.card := by
  classical
  refine ⟨H.image (fun e => s(e.1, e.2)), ?_, ?_⟩
  · intro z
    induction z using Sym2.ind with
    | h a b =>
      simp only [Finset.mem_image, SimpleGraph.mem_edgeSet, SG, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨⟨x, y⟩, hxy, hz⟩
        have hlt : x < y := (Finset.mem_filter.mp (hH hxy)).2
        have hxy' : edge x y = (x, y) := by
          simp [edge, min_eq_left hlt.le, max_eq_right hlt.le]
        rw [Sym2.eq_iff] at hz
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ne_of_lt hlt, Or.inl (by rw [hxy']; exact hxy)⟩
        · exact ⟨(ne_of_lt hlt).symm, Or.inr (by rw [hxy']; exact hxy)⟩
      · rintro ⟨hne, h | h⟩
        · refine ⟨edge a b, h, ?_⟩
          rcases le_total a b with hab | hab
          · simp [edge, min_eq_left hab, max_eq_right hab]
          · simp [edge, min_eq_right hab, max_eq_left hab, Sym2.eq_swap]
        · refine ⟨edge b a, h, ?_⟩
          rcases le_total a b with hab | hab
          · simp [edge, min_eq_right hab, max_eq_left hab]
          · simp [edge, min_eq_left hab, max_eq_right hab, Sym2.eq_swap]
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' : x.1 < x.2 := (Finset.mem_filter.mp (hH hx)).2
    have hy' : y.1 < y.2 := (Finset.mem_filter.mp (hH hy)).2
    simp only [Sym2.eq_iff] at hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      rw [h1, h2] at hx'
      exact absurd hy' (not_lt.mpr hx'.le)

theorem components_eq {n : ℕ} (H : Edges n) (hH : H ⊆ complete n) (hc : cycles H = ∅) :
    components H = n - H.card := by
  classical
  obtain ⟨E, hE, hEc⟩ := edges_card H hH
  have hf := forest_count (SG H) (acyclic_of H hc) E hE
  have e : components H =
      (Finset.univ.filter (fun v : Fin n => ∀ w, (SG H).Reachable v w → v ≤ w)).card := by
    unfold components
    congr 1
    apply Finset.filter_congr
    intro v _
    simp only [reach_iff]
  rw [e]
  omega

open Classical in
theorem handshake_comp {n : ℕ} (H : Edges n) (hH : H ⊆ complete n) (v : Fin n) :
    Even (∑ w ∈ Finset.univ.filter (fun w => reachable H v w), degree H w) := by
  classical
  simp only [degree, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.even_sum
  intro e he
  have hlt : e.1 < e.2 := (Finset.mem_filter.mp (hH he)).2
  have hne : e.1 ≠ e.2 := ne_of_lt hlt
  have he12 : edge e.1 e.2 ∈ H := by
    simpa [edge, min_eq_left hlt.le, max_eq_right hlt.le] using he
  have he21 : edge e.2 e.1 ∈ H := by
    rw [edge_comm]
    exact he12
  have hr : reachable H v e.1 ↔ reachable H v e.2 := by
    constructor
    · intro h
      exact Relation.ReflTransGen.tail h he12
    · intro h
      exact Relation.ReflTransGen.tail h he21
  have hs : ∀ w : Fin n,
      (if e.1 = w ∨ e.2 = w then (1 : ℕ) else 0) =
        (if e.1 = w then 1 else 0) + (if e.2 = w then 1 else 0) := by
    intro w
    by_cases h1 : e.1 = w
    · have h2 : e.2 ≠ w := by
        intro h2
        exact hne (h1.trans h2.symm)
      simp [h1, h2]
    · simp [h1]
  simp_rw [hs]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hr]
  exact ⟨_, rfl⟩

theorem degree_erase {n : ℕ} (H : Edges n) (hH : H ⊆ complete n) (e : Fin n × Fin n)
    (he : e ∈ H) (w : Fin n) :
    degree (H.erase e) w + (if e.1 = w ∨ e.2 = w then 1 else 0) = degree H w := by
  unfold degree
  rw [Finset.filter_erase]
  split_ifs with h
  · have hm : e ∈ H.filter (fun e' => e'.1 = w ∨ e'.2 = w) := Finset.mem_filter.mpr ⟨he, h⟩
    rw [Finset.card_erase_of_mem hm]
    have : 0 < (H.filter fun e' => e'.1 = w ∨ e'.2 = w).card := Finset.card_pos.mpr ⟨e, hm⟩
    omega
  · have hm : e ∉ H.filter (fun e' => e'.1 = w ∨ e'.2 = w) :=
      fun hm => h (Finset.mem_filter.mp hm).2
    rw [Finset.erase_eq_of_notMem hm]
    rfl

theorem bridge {n : ℕ} (H : Edges n) (hH : H ⊆ complete n) (hc : cycles H = ∅)
    (e : Fin n × Fin n) (he : e ∈ H) : ¬ reachable (H.erase e) e.1 e.2 := by
  intro hr
  have hlt : e.1 < e.2 := by
    have := hH he
    unfold complete at this
    simpa using this
  have hedge : edge e.1 e.2 = e := by
    unfold edge
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
  have hadj : (SG H).Adj e.1 e.2 := by
    simp only [SG, SimpleGraph.fromRel_adj]
    exact ⟨ne_of_lt hlt, Or.inl (by rw [hedge]; exact he)⟩
  have hb := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp (acyclic_of H hc)) hadj
  rw [SimpleGraph.isBridge_iff] at hb
  apply hb
  rw [reach_iff] at hr
  refine SimpleGraph.Reachable.mono ?_ hr
  intro u v huv
  simp only [SG, SimpleGraph.fromRel_adj, Finset.mem_erase] at huv
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨?_, ?_⟩
  · simp only [SG, SimpleGraph.fromRel_adj]
    refine ⟨huv.1, ?_⟩
    rcases huv.2 with h1 | h1
    · exact Or.inl h1.2
    · exact Or.inr h1.2
  · simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases huv.2 with h1 | h1
      · exact h1.1 hedge
      · exact h1.1 (by rw [edge_comm]; exact hedge)
    · rcases huv.2 with h1 | h1
      · exact h1.1 (by rw [edge_comm]; exact hedge)
      · exact h1.1 hedge

theorem odd_case {n : ℕ} (H : Edges n) (hH : H ⊆ complete n) (hc : cycles H = ∅)
    (hdeg : ∀ v, Even (degree H v)) : H = ∅ := by
  classical
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hnr := bridge H hH hc e he
  have hH'sub : H.erase e ⊆ complete n := (Finset.erase_subset _ _).trans hH
  have hs := handshake_comp (H.erase e) hH'sub e.1
  set K := Finset.univ.filter (fun w => reachable (H.erase e) e.1 w) with hK
  have haK : e.1 ∈ K := by
    rw [hK, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hbK : ∀ w ∈ K, w ≠ e.2 := by
    intro w hw hwb
    subst hwb
    rw [hK, Finset.mem_filter] at hw
    exact hnr hw.2
  have h1 : ∑ w ∈ K, (if e.1 = w ∨ e.2 = w then 1 else 0) = 1 := by
    have h2 : ∑ w ∈ K, (if e.1 = w ∨ e.2 = w then 1 else 0) =
        ∑ w ∈ K, (if e.1 = w then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro w hw
      have hw2 := hbK w hw
      by_cases h : e.1 = w
      · simp [h]
      · have h3 : ¬ e.2 = w := fun h' => hw2 h'.symm
        simp [h, h3]
    rw [h2, Finset.sum_ite_eq, if_pos haK]
  have hsum : ∑ w ∈ K, degree H w = ∑ w ∈ K, degree (H.erase e) w + 1 := by
    rw [← h1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    exact (degree_erase H hH e he w).symm
  have hev : Even (∑ w ∈ K, degree H w) := Finset.even_sum _ (fun w _ => hdeg w)
  rw [hsum] at hev
  exact (Nat.even_add_one.mp hev) hs

theorem even_case {n : ℕ} (H : Edges n) (hH : H ⊆ complete n)
    (hdeg : ∀ v, Odd (degree H v)) (v : Fin n) : Even (componentSize H v) := by
  classical
  have h := handshake_comp H hH v
  have e : componentSize H v = (Finset.univ.filter (fun w => reachable H v w)).card := by
    unfold componentSize
    rfl
  have h1 : (∑ w ∈ Finset.univ.filter (fun w => reachable H v w), degree H w) % 2
      = (Finset.univ.filter (fun w => reachable H v w)).card % 2 := by
    rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_nat_mod]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    rw [Nat.odd_iff.mp (hdeg w)]
  rw [e, Nat.even_iff]
  rw [Nat.even_iff] at h
  omega

/-! The removal process along a path of positive weight. -/

theorem trans_ne_zero {n : ℕ} {G H : Edges n} (h : transition G H ≠ 0) :
    (cycles G = ∅ ∧ H = G) ∨ (∃ C ∈ cycles G, H = G \ C) := by
  classical
  unfold transition at h
  simp only at h
  by_cases hc : cycles G = ∅
  · rw [if_pos hc] at h
    by_cases hH : H = G
    · exact Or.inl ⟨hc, hH⟩
    · rw [if_neg hH] at h
      exact absurd rfl h
  · rw [if_neg hc] at h
    right
    have hpos : ((cycles G).filter (fun C => H = G \ C)).card ≠ 0 := by
      intro h0
      apply h
      rw [h0]
      simp
    obtain ⟨C, hC⟩ := Finset.card_ne_zero.mp hpos
    rw [Finset.mem_filter] at hC
    exact ⟨C, hC.1, hC.2⟩

theorem path_pos {n t : ℕ} {G : Edges n} {p : Fin (t + 1) → Edges n}
    (hp : 0 < pathWeight G p) :
    p 0 = G ∧ ∀ i : Fin t, transition (p i.castSucc) (p i.succ) ≠ 0 := by
  unfold pathWeight at hp
  by_cases h0 : p 0 = G
  · rw [if_pos h0] at hp
    exact ⟨h0, fun i => Finset.prod_ne_zero_iff.mp (ne_of_gt hp) i (Finset.mem_univ _)⟩
  · rw [if_neg h0] at hp
    exact absurd hp (lt_irrefl 0)

theorem path_inv {n t : ℕ} (p : Fin (t + 1) → Edges n) (hp : 0 < pathWeight (complete n) p) :
    ∀ j (hj : j ≤ t), p ⟨j, by omega⟩ ⊆ complete n ∧
      (∀ v, degree (p ⟨j, by omega⟩) v % 2 = (n - 1) % 2) ∧
      (cycles (p ⟨j, by omega⟩) = ∅ ∨ (p ⟨j, by omega⟩).card + 3 * j ≤ (complete n).card) := by
  obtain ⟨h0, hstep⟩ := path_pos hp
  intro j
  induction j with
  | zero =>
    intro hj
    have h00 : p ⟨0, by omega⟩ = complete n := by
      rw [← h0]
      rfl
    rw [h00]
    refine ⟨subset_rfl, fun v => by rw [degree_complete], Or.inr (by simp)⟩
  | succ j ih =>
    intro hj
    obtain ⟨hs, hd, hc⟩ := ih (by omega)
    have htr := hstep ⟨j, by omega⟩
    have e1 : (⟨j, by omega⟩ : Fin t).castSucc = ⟨j, by omega⟩ := rfl
    have e2 : (⟨j, by omega⟩ : Fin t).succ = ⟨j + 1, by omega⟩ := rfl
    rw [e1, e2] at htr
    rcases trans_ne_zero htr with ⟨hce, heq⟩ | ⟨C, hC, heq⟩
    · rw [heq]
      exact ⟨hs, hd, Or.inl hce⟩
    · rw [heq]
      refine ⟨Finset.sdiff_subset.trans hs, fun v => by rw [degree_sdiff hC, hd v], ?_⟩
      right
      have hCsub := cycle_subset hC
      have h3 := cycle_card hC
      have hcard := Finset.card_sdiff_add_card_eq_card hCsub
      rcases hc with hce | hc
      · exfalso
        rw [hce] at hC
        simp at hC
      · omega

theorem final_facts {n : ℕ} (p : Fin (n.choose 2 / 3 + 1) → Edges n)
    (hp : 0 < pathWeight (complete n) p) :
    p (Fin.last _) ⊆ complete n ∧ (∀ v, degree (p (Fin.last _)) v % 2 = (n - 1) % 2) ∧
      cycles (p (Fin.last _)) = ∅ := by
  obtain ⟨hs, hd, hc⟩ := path_inv p hp (n.choose 2 / 3) le_rfl
  show p ⟨n.choose 2 / 3, by omega⟩ ⊆ complete n ∧
    (∀ v, degree (p ⟨n.choose 2 / 3, by omega⟩) v % 2 = (n - 1) % 2) ∧
      cycles (p ⟨n.choose 2 / 3, by omega⟩) = ∅
  refine ⟨hs, hd, ?_⟩
  rcases hc with hc | hc
  · exact hc
  · rw [card_complete] at hc
    apply Finset.eq_empty_of_forall_notMem
    intro C hC
    have h3 := cycle_card hC
    have hle := Finset.card_le_card (cycle_subset hC)
    have h4 := Nat.div_add_mod (n.choose 2) 3
    have h5 := Nat.mod_lt (n.choose 2) (by norm_num : 3 > 0)
    omega

end OMA.S_mo_160481.Pf

open OMA.S_mo_160481 OMA.S_mo_160481.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_160481.main := by
  refine ⟨fun n t statistic => part1_gen statistic t (complete n), ?_⟩
  intro n p
  dsimp only
  intro hp
  obtain ⟨hsub, hdeg, hcyc⟩ := final_facts p hp
  refine ⟨hcyc, hdeg, components_eq _ hsub hcyc, ?_, ?_⟩
  · intro hn
    apply odd_case _ hsub hcyc
    intro v
    have h1 := hdeg v
    obtain ⟨k, hk⟩ := hn
    have : (n - 1) % 2 = 0 := by omega
    exact Nat.even_iff.mpr (by omega)
  · intro hn v
    apply even_case _ hsub _ v
    intro w
    have h1 := hdeg w
    obtain ⟨k, hk⟩ := hn
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) w.isLt
    exact Nat.odd_iff.mpr (by omega)
