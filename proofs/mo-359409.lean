import OMAStatements.S_mo_359409

namespace Sol359409

open OMA.S_mo_359409

def w : Fin 7 → Fin 5 → ℤ :=
  ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![-1, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], ![0, 0, -1, -1, -1]]

noncomputable def v : Fin 7 → Fin 5 → ℝ := fun i k => ((w i k : ℤ) : ℝ)

lemma w_inj : Function.Injective w := by decide

lemma v_inj : Function.Injective v := by
  intro i j h
  apply w_inj
  funext k
  have := congrFun h k
  simpa [v] using this

lemma fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  revert i; decide

lemma fin5_cases (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  revert k; decide

noncomputable def lin (c : Fin 5 → ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := c 0 * x 0 + c 1 * x 1 + c 2 * x 2 + c 3 * x 3 + c 4 * x 4
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma exists_lin (a : Fin 7 → ℝ) (hA : a 0 + a 1 + a 2 = 0) (hB : a 3 + a 4 + a 5 + a 6 = 0) :
    ∃ L : (Fin 5 → ℝ) →ₗ[ℝ] ℝ, ∀ i, L (v i) = a i := by
  refine ⟨lin ![a 0, a 1, a 3, a 4, a 5], fun i => ?_⟩
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [lin, v, w] <;> linarith

lemma sumA (L : (Fin 5 → ℝ) →ₗ[ℝ] ℝ) : L (v 0) + L (v 1) + L (v 2) = 0 := by
  rw [← map_add, ← map_add]
  have : v 0 + v 1 + v 2 = 0 := by
    funext k
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> simp [v, w]
  rw [this, map_zero]

lemma sumB (L : (Fin 5 → ℝ) →ₗ[ℝ] ℝ) : L (v 3) + L (v 4) + L (v 5) + L (v 6) = 0 := by
  rw [← map_add, ← map_add, ← map_add]
  have : v 3 + v 4 + v 5 + v 6 = 0 := by
    funext k
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> simp [v, w]
  rw [this, map_zero]

def P (T : Set (Fin 7)) : Prop :=
  T = Set.univ ∨ (¬ ((0 : Fin 7) ∈ T ∧ (1 : Fin 7) ∈ T ∧ (2 : Fin 7) ∈ T) ∧
    ¬ ((3 : Fin 7) ∈ T ∧ (4 : Fin 7) ∈ T ∧ (5 : Fin 7) ∈ T ∧ (6 : Fin 7) ∈ T))

lemma face_P {T : Set (Fin 7)} (h : T ∈ vertexFaces v) : P T := by
  obtain ⟨L, c, hle, rfl⟩ := h
  have hA := sumA L
  have hB := sumB L
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  have h3 := hle 3
  have h4 := hle 4
  have h5 := hle 5
  have h6 := hle 6
  by_cases hA' : L (v 0) = c ∧ L (v 1) = c ∧ L (v 2) = c
  · left
    obtain ⟨e0, e1, e2⟩ := hA'
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  by_cases hB' : L (v 3) = c ∧ L (v 4) = c ∧ L (v 5) = c ∧ L (v 6) = c
  · left
    obtain ⟨e3, e4, e5, e6⟩ := hB'
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  right
  exact ⟨hA', hB'⟩

lemma partA (p0 p1 p2 : Prop) (h : ¬ (p0 ∧ p1 ∧ p2)) :
    ∃ x0 x1 x2 : ℝ, x0 + x1 + x2 = 0 ∧ x0 ≤ 1 ∧ x1 ≤ 1 ∧ x2 ≤ 1 ∧
      (x0 = 1 ↔ p0) ∧ (x1 = 1 ↔ p1) ∧ (x2 = 1 ↔ p2) := by
  classical
  refine ⟨if p0 then 1 else -((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0))
      / (3 - ((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0))),
    if p1 then 1 else -((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0))
      / (3 - ((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0))),
    if p2 then 1 else -((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0))
      / (3 - ((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0))), ?_⟩
  by_cases h0 : p0 <;> by_cases h1 : p1 <;> by_cases h2 : p2 <;>
    simp only [h0, h1, h2, if_true, if_false, and_self, not_true_eq_false] at h ⊢ <;>
    norm_num

lemma partB (p0 p1 p2 p3 : Prop) (h : ¬ (p0 ∧ p1 ∧ p2 ∧ p3)) :
    ∃ x0 x1 x2 x3 : ℝ, x0 + x1 + x2 + x3 = 0 ∧ x0 ≤ 1 ∧ x1 ≤ 1 ∧ x2 ≤ 1 ∧ x3 ≤ 1 ∧
      (x0 = 1 ↔ p0) ∧ (x1 = 1 ↔ p1) ∧ (x2 = 1 ↔ p2) ∧ (x3 = 1 ↔ p3) := by
  classical
  refine ⟨if p0 then 1 else -((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0)
        + (if p3 then 1 else 0))
      / (4 - ((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0)
        + (if p3 then 1 else 0))),
    if p1 then 1 else -((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0)
        + (if p3 then 1 else 0))
      / (4 - ((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0)
        + (if p3 then 1 else 0))),
    if p2 then 1 else -((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0)
        + (if p3 then 1 else 0))
      / (4 - ((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0)
        + (if p3 then 1 else 0))),
    if p3 then 1 else -((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0)
        + (if p3 then 1 else 0))
      / (4 - ((if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0)
        + (if p3 then 1 else 0))), ?_⟩
  by_cases h0 : p0 <;> by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;>
    simp only [h0, h1, h2, h3, if_true, if_false, and_self, not_true_eq_false] at h ⊢ <;>
    norm_num

lemma P_face {T : Set (Fin 7)} (h : P T) : T ∈ vertexFaces v := by
  rcases h with rfl | ⟨hA, hB⟩
  · exact ⟨0, 0, fun i => by simp, by ext; simp⟩
  obtain ⟨x0, x1, x2, sA, l0, l1, l2, i0, i1, i2⟩ := partA _ _ _ hA
  obtain ⟨y0, y1, y2, y3, sB, m0, m1, m2, m3, j0, j1, j2, j3⟩ := partB _ _ _ _ hB
  obtain ⟨L, hL⟩ := exists_lin ![x0, x1, x2, y0, y1, y2, y3] (by simpa using sA)
    (by simpa using sB)
  refine ⟨L, 1, fun i => ?_, ?_⟩
  · rw [hL]
    rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa
  · ext i
    simp only [Set.mem_ofPred_eq, hL]
    rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using i0.symm
    · simpa using i1.symm
    · simpa using i2.symm
    · simpa using j0.symm
    · simpa using j1.symm
    · simpa using j2.symm
    · simpa using j3.symm

lemma faces_iff (T : Set (Fin 7)) : T ∈ vertexFaces v ↔ P T := ⟨face_P, P_face⟩

def Q (s : Finset (Fin 7)) : Prop :=
  s = Finset.univ ∨ (¬ ((0 : Fin 7) ∈ s ∧ (1 : Fin 7) ∈ s ∧ (2 : Fin 7) ∈ s) ∧
    ¬ ((3 : Fin 7) ∈ s ∧ (4 : Fin 7) ∈ s ∧ (5 : Fin 7) ∈ s ∧ (6 : Fin 7) ∈ s))

instance : DecidablePred Q := fun s => by unfold Q; infer_instance

lemma PQ (s : Finset (Fin 7)) : P (s : Set (Fin 7)) ↔ Q s := by
  simp only [P, Q, Finset.coe_eq_univ, Finset.mem_coe]

lemma card_eq (p : Set (Fin 7) → Prop) (q : Finset (Fin 7) → Prop) [DecidablePred q]
    (h : ∀ s : Finset (Fin 7), p (s : Set (Fin 7)) ↔ q s) :
    Nat.card {T // p T} = (Finset.univ.filter q).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Fintype.finsetEquivSet.subtypeEquiv (fun s => (h s).symm)).symm)

lemma single_face (i : Fin 7) : ({i} : Set (Fin 7)) ∈ vertexFaces v := by
  have hq : Q {i} := by revert i; decide
  have := (PQ {i}).2 hq
  rw [Finset.coe_singleton] at this
  exact P_face this

lemma pair_face (a b : Fin 7) : ({a, b} : Set (Fin 7)) ∈ vertexFaces v := by
  have hq : Q {a, b} := by revert a b; decide
  have := (PQ {a, b}).2 hq
  rw [Finset.coe_pair] at this
  exact P_face this

lemma v_span : affineSpan ℝ (Set.range v) = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin 5 → ℝ)
    (Fin 5 → ℝ) (Set.range_nonempty v)]
  have hd : ∀ i j, v i - v j ∈ vectorSpan ℝ (Set.range v) := fun i j => by
    rw [← vsub_eq_sub]
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)
  have hb : ∀ k : Fin 5, (fun j : Fin 5 => if k = j then (1 : ℝ) else 0) ∈
      vectorSpan ℝ (Set.range v) := by
    intro k
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
    · have e : (fun j : Fin 5 => if (0 : Fin 5) = j then (1 : ℝ) else 0) =
          (1 / 3 : ℝ) • ((v 0 - v 1) + (v 0 - v 2)) := by
        funext j
        rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> simp [v, w] <;> norm_num
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hd 0 1) (hd 0 2))
    · have e : (fun j : Fin 5 => if (1 : Fin 5) = j then (1 : ℝ) else 0) =
          (1 / 3 : ℝ) • ((v 1 - v 0) + (v 1 - v 2)) := by
        funext j
        rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> simp [v, w] <;> norm_num
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hd 1 0) (hd 1 2))
    · have e : (fun j : Fin 5 => if (2 : Fin 5) = j then (1 : ℝ) else 0) =
          (1 / 4 : ℝ) • ((v 3 - v 4) + (v 3 - v 5) + (v 3 - v 6)) := by
        funext j
        rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> simp [v, w] <;> norm_num
      rw [e]
      exact Submodule.smul_mem _ _
        (Submodule.add_mem _ (Submodule.add_mem _ (hd 3 4) (hd 3 5)) (hd 3 6))
    · have e : (fun j : Fin 5 => if (3 : Fin 5) = j then (1 : ℝ) else 0) =
          (1 / 4 : ℝ) • ((v 4 - v 3) + (v 4 - v 5) + (v 4 - v 6)) := by
        funext j
        rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> simp [v, w] <;> norm_num
      rw [e]
      exact Submodule.smul_mem _ _
        (Submodule.add_mem _ (Submodule.add_mem _ (hd 4 3) (hd 4 5)) (hd 4 6))
    · have e : (fun j : Fin 5 => if (4 : Fin 5) = j then (1 : ℝ) else 0) =
          (1 / 4 : ℝ) • ((v 5 - v 3) + (v 5 - v 4) + (v 5 - v 6)) := by
        funext j
        rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> simp [v, w] <;> norm_num
      rw [e]
      exact Submodule.smul_mem _ _
        (Submodule.add_mem _ (Submodule.add_mem _ (hd 5 3) (hd 5 4)) (hd 5 6))
  rw [eq_top_iff]
  intro x _
  rw [pi_eq_sum_univ x]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hb k))

lemma card_above (i : Fin 7) (hi : ({i} : Set (Fin 7)) ∈ vertexFaces v) :
    Nat.card {x : ↥(vertexFaces v) // (⟨{i}, hi⟩ : ↥(vertexFaces v)) ≤ x} =
      (Finset.univ.filter (fun s => Q s ∧ i ∈ s)).card := by
  have e1 : Nat.card {x : ↥(vertexFaces v) // (⟨{i}, hi⟩ : ↥(vertexFaces v)) ≤ x} =
      Nat.card {T : Set (Fin 7) // T ∈ vertexFaces v ∧ ({i} : Set (Fin 7)) ⊆ T} :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ vertexFaces v)
      (fun T => ({i} : Set (Fin 7)) ⊆ T))
  rw [e1]
  exact card_eq _ _ (fun s => by
    rw [faces_iff, PQ, Set.singleton_subset_iff, Finset.mem_coe])

lemma count0 : (Finset.univ.filter (fun s => Q s ∧ (0 : Fin 7) ∈ s)).card = 46 := by decide

lemma count3 : (Finset.univ.filter (fun s => Q s ∧ (3 : Fin 7) ∈ s)).card = 50 := by decide

end Sol359409

open Sol359409 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359409.main) := by
  intro h
  obtain ⟨e, he⟩ := h 5 7 v v_inj v_span single_face
    (fun i j => ⟨Equiv.swap i j, Equiv.swap_apply_left i j,
      fun a b _ => iff_of_true (pair_face a b) (pair_face _ _)⟩) 0 3
  have hab : e ⟨{0}, single_face 0⟩ = ⟨{3}, single_face 3⟩ := Subtype.ext he
  have hc : Nat.card {x : ↥(OMA.S_mo_359409.vertexFaces v) // (⟨{0}, single_face 0⟩ :
        ↥(OMA.S_mo_359409.vertexFaces v)) ≤ x} =
      Nat.card {y : ↥(OMA.S_mo_359409.vertexFaces v) // (⟨{3}, single_face 3⟩ :
        ↥(OMA.S_mo_359409.vertexFaces v)) ≤ y} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv (fun x => by
      rw [← hab]
      exact e.le_iff_le.symm))
  rw [card_above, card_above, count0, count3] at hc
  exact absurd hc (by norm_num)
