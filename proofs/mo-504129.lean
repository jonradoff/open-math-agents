import OMAStatements.S_mo_504129

namespace OMA.S_mo_504129.Pf

open MvPolynomial OMA.S_mo_504129

/-! Generic regular-sequence facts (any commutative ring) -/

theorem reg_nil {A : Type} [CommRing A] [Nontrivial A] :
    RingTheory.Sequence.IsRegular A ([] : List A) := by
  exact RingTheory.Sequence.IsRegular.nil _ _

theorem ofList_one_eq {A : Type} [CommRing A] (a : A) :
    (Ideal.ofList [a] • ⊤ : Submodule A A) = Ideal.span {a} := by
  simp [Ideal.ofList_cons, Ideal.smul_eq_mul, Ideal.mul_top]

theorem ofList_two_eq {A : Type} [CommRing A] (a b : A) :
    (Ideal.ofList [a, b] • ⊤ : Submodule A A) = Ideal.span {a, b} := by
  simp [Ideal.ofList_cons, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_insert]

theorem reg_one {A : Type} [CommRing A] (a : A) (ha : IsSMulRegular A a)
    (htop : Ideal.span {a} ≠ ⊤) : RingTheory.Sequence.IsRegular A [a] := by
  refine ⟨?_, ?_⟩
  · exact (RingTheory.Sequence.isWeaklyRegular_cons_iff A a []).mpr
      ⟨ha, RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
  · intro h
    apply htop
    rw [ofList_one_eq] at h
    exact h.symm

theorem reg_two {A : Type} [CommRing A] (a b : A) (ha : IsSMulRegular A a)
    (hb : ∀ u w : A, b * u = a * w → ∃ w', u = a * w')
    (htop : Ideal.span {a, b} ≠ ⊤) : RingTheory.Sequence.IsRegular A [a, b] := by
  refine ⟨⟨fun i hi => ?_⟩, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · intro x y hxy
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      simp only [Submodule.mkQ_apply, List.getElem_cons_zero, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq] at hxy ⊢
      simp only [List.take_zero, Ideal.ofList_nil, Submodule.bot_smul, Submodule.mem_bot] at hxy ⊢
      simp only [smul_eq_mul] at hxy ⊢
      have h0 : a • (x - y) = a • 0 := by
        rw [smul_eq_mul, smul_zero, mul_sub]
        exact hxy
      exact sub_eq_zero.mpr (sub_eq_zero.mp (ha h0))
    · intro x y hxy
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      simp only [Submodule.mkQ_apply, List.getElem_cons_succ, List.getElem_cons_zero,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hxy ⊢
      simp only [List.take_succ_cons, List.take_zero, ofList_one_eq] at hxy ⊢
      simp only [smul_eq_mul] at hxy ⊢
      rw [Ideal.mem_span_singleton'] at hxy
      obtain ⟨w, hw⟩ := hxy
      obtain ⟨w', hw'⟩ := hb (x - y) w (by rw [mul_sub, ← hw, mul_comm])
      rw [hw', Ideal.mem_span_singleton']
      exact ⟨w', mul_comm _ _⟩
  · intro h
    apply htop
    rw [ofList_two_eq] at h
    exact h.symm

theorem not_reg_two {A : Type} [CommRing A] (a b u : A) (rest : List A)
    (h1 : ∃ w, b * u = a * w) (h2 : ¬ ∃ w, u = a * w) :
    ¬ RingTheory.Sequence.IsRegular A (a :: b :: rest) := by
  intro hreg
  have hr := hreg.toIsWeaklyRegular.regular_mod_prev 1 (by simp)
  simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
    List.getElem_cons_zero] at hr
  obtain ⟨w, hw⟩ := h1
  apply h2
  have hz : (Submodule.Quotient.mk u : A ⧸ (Ideal.ofList [a] • ⊤ : Submodule A A)) = 0 := by
    apply hr
    show b • (Submodule.Quotient.mk u : A ⧸ (Ideal.ofList [a] • ⊤ : Submodule A A)) = b • 0
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ofList_one_eq,
      smul_eq_mul, hw]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  rw [Submodule.Quotient.mk_eq_zero, ofList_one_eq, Ideal.mem_span_singleton'] at hz
  obtain ⟨w', hw'⟩ := hz
  exact ⟨w', by rw [← hw', mul_comm]⟩

theorem not_reg_three {A : Type} [CommRing A] (a b c u : A)
    (h1 : ∃ w0 w1, c * u = a * w0 + b * w1) (h2 : ¬ ∃ w0 w1, u = a * w0 + b * w1) :
    ¬ RingTheory.Sequence.IsRegular A [a, b, c] := by
  intro hreg
  have hr := hreg.toIsWeaklyRegular.regular_mod_prev 2 (by simp)
  simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
    List.getElem_cons_zero] at hr
  obtain ⟨w0, w1, hw⟩ := h1
  apply h2
  have hz : (Submodule.Quotient.mk u : A ⧸ (Ideal.ofList [a, b] • ⊤ : Submodule A A)) = 0 := by
    apply hr
    show c • (Submodule.Quotient.mk u : A ⧸ (Ideal.ofList [a, b] • ⊤ : Submodule A A)) = c • 0
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ofList_two_eq,
      smul_eq_mul, hw, Ideal.mem_span_pair]
    exact ⟨w0, w1, by ring⟩
  rw [Submodule.Quotient.mk_eq_zero, ofList_two_eq, Ideal.mem_span_pair] at hz
  obtain ⟨s0, s1, hs⟩ := hz
  exact ⟨s0, s1, by rw [← hs]; ring⟩

/-! Linear algebra in k³ -/

theorem m_le_three {k : Type} [Field k] (m : ℕ) (v : Fin m → Fin 3 → k)
    (h : LinearIndependent k v) : m ≤ 3 := by
  have := h.fintype_card_le_finrank
  simpa using this

theorem locus0 {k : Type} [Field k] (v : Fin 0 → Fin 3 → k) : ¬ LocusInE3Line v := by
  intro hL
  have := hL (fun _ => 1) (fun i => i.elim0)
  simp at this

theorem locus1 {k : Type} [Field k] (v : Fin 1 → Fin 3 → k) (h : v 0 ≠ 0) :
    ¬ LocusInE3Line v := by
  intro hL
  by_cases hab : v 0 0 = 0 ∧ v 0 1 = 0
  · have := hL ![1, 0, 0] (by
      intro i
      fin_cases i
      simp [Fin.sum_univ_three, hab.1])
    simp at this
  · have := hL ![v 0 1, -v 0 0, 0] (by
      intro i
      fin_cases i
      simp [Fin.sum_univ_three]
      ring)
    simp at this
    tauto

theorem indep2 {k : Type} [Field k] (v : Fin 2 → Fin 3 → k) (h : LinearIndependent k v) :
    ∀ s t : k, (∀ j, s * v 0 j + t * v 1 j = 0) → s = 0 ∧ t = 0 := by
  intro s t hst
  have := Fintype.linearIndependent_iff.mp h ![s, t] (by
    funext j
    simpa [Fin.sum_univ_two] using hst j)
  exact ⟨by simpa using this 0, by simpa using this 1⟩

theorem indep3_01 {k : Type} [Field k] (v : Fin 3 → Fin 3 → k) (h : LinearIndependent k v) :
    ∀ s t : k, (∀ j, s * v 0 j + t * v 1 j = 0) → s = 0 ∧ t = 0 := by
  intro s t hst
  have := Fintype.linearIndependent_iff.mp h ![s, t, 0] (by
    funext j
    simpa [Fin.sum_univ_three] using hst j)
  exact ⟨by simpa using this 0, by simpa using this 1⟩

theorem locus2 {k : Type} [Field k] (v : Fin 2 → Fin 3 → k) (h : LinearIndependent k v) :
    ¬ LocusInE3Line v ↔ (v 0 2 ≠ 0 ∨ v 1 2 ≠ 0) := by
  have hind := indep2 v h
  constructor
  · intro hL
    by_contra hcon
    push Not at hcon
    obtain ⟨hc, hd⟩ := hcon
    apply hL
    intro p hp
    have e0 := hp 0
    have e1 := hp 1
    simp only [Fin.sum_univ_three, hc, hd] at e0 e1
    have hD : v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0 := by
      intro hD
      obtain ⟨h1, h2⟩ := hind (v 1 1) (-v 0 1) (by
        intro j
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue]
          linear_combination hD
        · simp only [Fin.mk_one, Fin.isValue]
          ring
        · simp only [Fin.reduceFinMk, Fin.isValue, hc, hd]
          ring)
      obtain ⟨h3, h4⟩ := hind (v 1 0) (-v 0 0) (by
        intro j
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue]
          ring
        · simp only [Fin.mk_one, Fin.isValue]
          linear_combination -hD
        · simp only [Fin.reduceFinMk, Fin.isValue, hc, hd]
          ring)
      have := hind 1 0 (by
        intro j
        fin_cases j
        · simp [neg_eq_zero.mp h4]
        · simp [neg_eq_zero.mp h2]
        · simp [hc])
      exact one_ne_zero this.1
    constructor
    · exact (mul_eq_zero.mp (show p 0 * (v 0 0 * v 1 1 - v 0 1 * v 1 0) = 0 by
        linear_combination (v 1 1) * e0 - (v 0 1) * e1)).resolve_right hD
    · exact (mul_eq_zero.mp (show p 1 * (v 0 0 * v 1 1 - v 0 1 * v 1 0) = 0 by
        linear_combination (v 0 0) * e1 - (v 1 0) * e0)).resolve_right hD
  · intro h3 hL
    obtain ⟨hn0, hn1⟩ := hL ![v 0 1 * v 1 2 - v 0 2 * v 1 1, v 0 2 * v 1 0 - v 0 0 * v 1 2,
      v 0 0 * v 1 1 - v 0 1 * v 1 0] (by
        intro i
        fin_cases i <;> simp [Fin.sum_univ_three] <;> ring)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hn0 hn1
    obtain ⟨h1, h2⟩ := hind (v 1 2) (-v 0 2) (by
      intro j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue]
        linear_combination -hn1
      · simp only [Fin.mk_one, Fin.isValue]
        linear_combination hn0
      · simp only [Fin.reduceFinMk, Fin.isValue]
        ring)
    rcases h3 with h3 | h3
    · exact h3 (neg_eq_zero.mp h2)
    · exact h3 h1

theorem locus3 {k : Type} [Field k] (v : Fin 3 → Fin 3 → k) (h : LinearIndependent k v) :
    LocusInE3Line v := by
  intro p hp
  have hu : IsUnit (Matrix.of v) := (Matrix.linearIndependent_rows_iff_isUnit).mp h
  have hdet : (Matrix.of v).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have h0 : Matrix.mulVec (Matrix.of v) p = 0 := by
    funext i
    simpa [Matrix.mulVec, dotProduct] using hp i
  have := Matrix.eq_zero_of_mulVec_eq_zero hdet h0
  simp [this]

theorem c01_ne {k : Type} [Field k] (c : Fin 3 → k) (hc : c ≠ 0) (h2 : c 2 = 0) :
    c 0 ≠ 0 ∨ c 1 ≠ 0 := by
  by_contra hh
  push Not at hh
  apply hc
  funext j
  fin_cases j <;> simp [hh.1, hh.2, h2]

theorem pq_ne {k : Type} [Field k] (c d : Fin 3 → k)
    (hcd : ∀ s t : k, (∀ j, s * c j + t * d j = 0) → s = 0 ∧ t = 0)
    (h3 : c 2 ≠ 0 ∨ d 2 ≠ 0) : d 2 * c 0 - c 2 * d 0 ≠ 0 ∨ d 2 * c 1 - c 2 * d 1 ≠ 0 := by
  by_contra hh
  push Not at hh
  have key : ∀ j, d 2 * c j + -c 2 * d j = 0 := by
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]
      linear_combination hh.1
    · simp only [Fin.mk_one, Fin.isValue]
      linear_combination hh.2
    · simp only [Fin.reduceFinMk, Fin.isValue]
      ring
  obtain ⟨h1, h2⟩ := hcd (d 2) (-c 2) key
  rcases h3 with h3 | h3
  · exact h3 (neg_eq_zero.mp h2)
  · exact h3 h1

/-! The Stanley-Reisner ring -/

noncomputable def yy {k : Type} [Field k] (i : Fin 5) : SR k :=
  Ideal.Quotient.mk (srIdeal k) (X i)

noncomputable def cc {k : Type} [Field k] (a : k) : SR k := algebraMap k (SR k) a

theorem cst_ker {k : Type} [Field k] :
    ∀ a : MvPolynomial (Fin 5) k, a ∈ srIdeal k → constantCoeff a = 0 := by
  intro a ha
  have : srIdeal k ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin 5) k →+* k) := by
    unfold srIdeal
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  exact this ha

noncomputable def ev0 {k : Type} [Field k] : SR k →+* k :=
  Ideal.Quotient.lift (srIdeal k) constantCoeff cst_ker

theorem ev0_form {k : Type} [Field k] (c : Fin 3 → k) : ev0 (formImage c) = 0 := by
  simp [ev0, formImage]

theorem sr_nontrivial {k : Type} [Field k] : Nontrivial (SR k) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have := congrArg (ev0 (k := k)) h
  simp at this

theorem formImage_eq {k : Type} [Field k] (c : Fin 3 → k) :
    formImage c = cc (c 0) * (yy 0 - yy 3) + cc (c 1) * (yy 1 - yy 4) + cc (c 2) * yy 2 := by
  simp only [formImage, yy, cc, map_add, map_mul, map_sub]
  rfl

theorem rel03 {k : Type} [Field k] : (yy 0 : SR k) * yy 3 = 0 := by
  simp only [yy, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem rel04 {k : Type} [Field k] : (yy 0 : SR k) * yy 4 = 0 := by
  simp only [yy, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem rel13 {k : Type} [Field k] : (yy 1 : SR k) * yy 3 = 0 := by
  simp only [yy, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem rel14 {k : Type} [Field k] : (yy 1 : SR k) * yy 4 = 0 := by
  simp only [yy, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem id2 {k : Type} [Field k] (c d : Fin 3 → k) (hc : c 2 = 0) (hd : d 2 = 0) :
    formImage d * (cc (c 0) * yy 0 + cc (c 1) * yy 1) =
      formImage c * (cc (d 0) * yy 0 + cc (d 1) * yy 1) := by
  rw [formImage_eq, formImage_eq, hc, hd]
  simp only [cc, map_zero, zero_mul, add_zero]
  linear_combination (algebraMap k (SR k) (c 1) * algebraMap k (SR k) (d 0) -
      algebraMap k (SR k) (c 0) * algebraMap k (SR k) (d 1)) * (rel04 (k := k)) +
    (algebraMap k (SR k) (c 0) * algebraMap k (SR k) (d 1) -
      algebraMap k (SR k) (c 1) * algebraMap k (SR k) (d 0)) * (rel13 (k := k))

theorem id3 {k : Type} [Field k] (c d e : Fin 3 → k) :
    formImage e * (cc (d 2 * c 0 - c 2 * d 0) * yy 0 + cc (d 2 * c 1 - c 2 * d 1) * yy 1) =
      formImage c * (cc (d 2 * e 0 - e 2 * d 0) * yy 0 + cc (d 2 * e 1 - e 2 * d 1) * yy 1
          + cc (e 2) * formImage d) +
      formImage d * (cc (e 2 * c 0 - c 2 * e 0) * yy 0 + cc (e 2 * c 1 - c 2 * e 1) * yy 1
          - cc (e 2) * formImage c) := by
  simp only [formImage_eq, cc, map_sub, map_mul]
  set A := algebraMap k (SR k)
  linear_combination (A (c 0) * A (d 1) * A (e 2) - A (c 0) * A (d 2) * A (e 1) -
      A (c 1) * A (d 0) * A (e 2) + A (c 1) * A (d 2) * A (e 0) +
      A (c 2) * A (d 0) * A (e 1) - A (c 2) * A (d 1) * A (e 0)) * ((rel04 (k := k)) - (rel13 (k := k)))

/-- No nonzero combination p x₀ + q x₁ lies in the ideal of two linear forms
(dual-number test point x₀ = x₃ = p' ε, x₁ = x₄ = q' ε). -/
theorem not_mem_forms {k : Type} [Field k] (p q : k) (hpq : p ≠ 0 ∨ q ≠ 0) (c d : Fin 3 → k)
    (w0 w1 : SR k) : cc p * yy 0 + cc q * yy 1 ≠ formImage c * w0 + formImage d * w1 := by
  intro heq
  obtain ⟨x, y, hxy⟩ : ∃ x y : k, p * x + q * y ≠ 0 := by
    rcases hpq with hp | hq
    · exact ⟨1, 0, by simpa using hp⟩
    · exact ⟨0, 1, by simpa using hq⟩
  let θ0 : MvPolynomial (Fin 5) k →ₐ[k] DualNumber k :=
    aeval ![x • DualNumber.eps, y • DualNumber.eps, 0, x • DualNumber.eps, y • DualNumber.eps]
  have hker : ∀ a ∈ srIdeal k, θ0 a = 0 := by
    intro a ha
    have : srIdeal k ≤ RingHom.ker θ0.toRingHom := by
      unfold srIdeal
      rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        simp [θ0, smul_mul_assoc, mul_smul_comm, DualNumber.eps_mul_eps]
    exact this ha
  let θ : SR k →ₐ[k] DualNumber k := Ideal.Quotient.liftₐ (srIdeal k) θ0 hker
  have hmk : ∀ z, θ (Ideal.Quotient.mk (srIdeal k) z) = θ0 z := fun z => rfl
  have hform : ∀ c : Fin 3 → k, θ (formImage c) = 0 := by
    intro c
    rw [formImage, hmk]
    simp [θ0]
  have hθ := congrArg TrivSqZeroExt.snd (congrArg θ heq)
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, hform, hform, cc, cc,
    AlgHom.commutes, AlgHom.commutes, yy, yy, hmk, hmk] at hθ
  simp [θ0, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl] at hθ
  exact hxy (by linear_combination hθ)

theorem span_forms_ne_top {k : Type} [Field k] (s : Set (SR k))
    (hs : ∀ x ∈ s, ∃ c : Fin 3 → k, x = formImage c) : Ideal.span s ≠ ⊤ := by
  intro htop
  have hle : Ideal.span s ≤ RingHom.ker (ev0 (k := k)) := by
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨c, rfl⟩ := hs x hx
    exact ev0_form c
  rw [htop] at hle
  have : (1 : SR k) ∈ RingHom.ker (ev0 (k := k)) := hle trivial
  simp at this

/-! Face maps -/

noncomputable def lf {k : Type} [Field k] (c : Fin 3 → k) : MvPolynomial (Fin 3) k :=
  C (c 0) * X 0 + C (c 1) * X 1 + C (c 2) * X 2

noncomputable def f1map {k : Type} [Field k] : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 3) k :=
  aeval ![X 0, X 1, X 2, 0, 0]

noncomputable def f2map {k : Type} [Field k] : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 3) k :=
  aeval ![0, 0, X 2, -X 0, -X 1]

theorem f1_ker {k : Type} [Field k] : ∀ a : MvPolynomial (Fin 5) k, a ∈ srIdeal k → f1map a = 0 := by
  intro a ha
  have : srIdeal k ≤ RingHom.ker (f1map (k := k)).toRingHom := by
    unfold srIdeal
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [f1map]
  exact this ha

theorem f2_ker {k : Type} [Field k] : ∀ a : MvPolynomial (Fin 5) k, a ∈ srIdeal k → f2map a = 0 := by
  intro a ha
  have : srIdeal k ≤ RingHom.ker (f2map (k := k)).toRingHom := by
    unfold srIdeal
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [f2map]
  exact this ha

noncomputable def face1 {k : Type} [Field k] : SR k →ₐ[k] MvPolynomial (Fin 3) k :=
  Ideal.Quotient.liftₐ (srIdeal k) f1map f1_ker

noncomputable def face2 {k : Type} [Field k] : SR k →ₐ[k] MvPolynomial (Fin 3) k :=
  Ideal.Quotient.liftₐ (srIdeal k) f2map f2_ker

noncomputable def rho {k : Type} [Field k] : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
  aeval ![0, 0, X 2]

theorem face1_mk {k : Type} [Field k] (p : MvPolynomial (Fin 5) k) :
    face1 (Ideal.Quotient.mk (srIdeal k) p) = f1map p := by
  rfl

theorem face2_mk {k : Type} [Field k] (p : MvPolynomial (Fin 5) k) :
    face2 (Ideal.Quotient.mk (srIdeal k) p) = f2map p := by
  rfl

theorem face1_form {k : Type} [Field k] (c : Fin 3 → k) : face1 (formImage c) = lf c := by
  rw [formImage, face1_mk]
  simp [f1map, lf, MvPolynomial.algebraMap_eq]

theorem face2_form {k : Type} [Field k] (c : Fin 3 → k) : face2 (formImage c) = lf c := by
  rw [formImage, face2_mk]
  simp [f2map, lf, MvPolynomial.algebraMap_eq]

theorem rho_lf {k : Type} [Field k] (c : Fin 3 → k) : rho (lf c) = C (c 2) * X 2 := by
  simp [rho, lf, MvPolynomial.algebraMap_eq]

theorem rho_face {k : Type} [Field k] (u : SR k) : rho (face1 u) = rho (face2 u) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  have h : (rho (k := k)).comp f1map = (rho (k := k)).comp f2map := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [rho, f1map, f2map]
  have := AlgHom.congr_fun h p
  rw [face1_mk, face2_mk]
  exact this

noncomputable def ps1 {k : Type} [Field k] : MvPolynomial (Fin 3) k →ₐ[k] SR k :=
  aeval ![yy 0, yy 1, yy 2]

noncomputable def ps2 {k : Type} [Field k] : MvPolynomial (Fin 3) k →ₐ[k] SR k :=
  aeval ![-yy 3, -yy 4, yy 2]

theorem face1_yy {k : Type} [Field k] (i : Fin 5) :
    face1 (yy i : SR k) = ![X 0, X 1, X 2, 0, 0] i := by
  rw [yy, face1_mk]
  simp [f1map]

theorem face2_yy {k : Type} [Field k] (i : Fin 5) :
    face2 (yy i : SR k) = ![0, 0, X 2, -X 0, -X 1] i := by
  rw [yy, face2_mk]
  simp [f2map]

theorem f1ps1 {k : Type} [Field k] : (face1 (k := k)).comp ps1 = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [ps1, face1_yy]

theorem f1ps2 {k : Type} [Field k] : (face1 (k := k)).comp ps2 = rho := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [ps2, rho, face1_yy]

theorem f2ps1 {k : Type} [Field k] : (face2 (k := k)).comp ps1 = rho := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [ps1, rho, face2_yy]

theorem f2ps2 {k : Type} [Field k] : (face2 (k := k)).comp ps2 = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [ps2, face2_yy]

theorem rhorho {k : Type} [Field k] : (rho (k := k)).comp rho = rho := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [rho]

theorem p12rho {k : Type} [Field k] : (ps1 (k := k)).comp rho = (ps2 (k := k)).comp rho := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [rho, ps1, ps2]

theorem subrho {k : Type} [Field k] (B : MvPolynomial (Fin 3) k) :
    B - rho B ∈ Ideal.span {(X 0 : MvPolynomial (Fin 3) k), X 1} := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    simp [rho]
  | add p q hp hq =>
    have := add_mem hp hq
    rw [map_add]
    convert this using 1
    ring
  | mul_X p n hp =>
    fin_cases n
    · have h : p * X 0 - rho (p * X 0) = p * X 0 := by simp [rho]
      simp only [Fin.zero_eta, Fin.isValue] at h ⊢
      rw [h]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span (by simp))
    · have h : p * X 1 - rho (p * X 1) = p * X 1 := by simp [rho]
      simp only [Fin.mk_one, Fin.isValue] at h ⊢
      rw [h]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span (by simp))
    · have h : p * X 2 - rho (p * X 2) = (p - rho p) * X 2 := by
        simp [rho]
        ring
      simp only [Fin.reduceFinMk, Fin.isValue] at h ⊢
      rw [h]
      exact Ideal.mul_mem_right _ _ hp

theorem ps1_X {k : Type} [Field k] :
    ps1 (X 0 : MvPolynomial (Fin 3) k) = yy 0 ∧ ps1 (X 1 : MvPolynomial (Fin 3) k) = yy 1 ∧
      ps1 (X 2 : MvPolynomial (Fin 3) k) = yy 2 := by
  simp [ps1]

theorem ps2_X {k : Type} [Field k] :
    ps2 (X 0 : MvPolynomial (Fin 3) k) = -yy 3 ∧ ps2 (X 1 : MvPolynomial (Fin 3) k) = -yy 4 ∧
      ps2 (X 2 : MvPolynomial (Fin 3) k) = yy 2 := by
  simp [ps2]

theorem mix2 {k : Type} [Field k] (B : MvPolynomial (Fin 3) k) :
    ∃ f g : MvPolynomial (Fin 3) k, ps2 B = ps1 (rho B) - ps2 f * yy 3 - ps2 g * yy 4 := by
  obtain ⟨f, g, hfg⟩ := Ideal.mem_span_pair.mp (subrho B)
  refine ⟨f, g, ?_⟩
  have hB : B = rho B + (f * X 0 + g * X 1) := by
    rw [hfg]
    ring
  have h1 : ps2 (rho B) = ps1 (rho B) := (AlgHom.congr_fun p12rho B).symm
  conv_lhs => rw [hB]
  rw [map_add, h1, map_add, map_mul, map_mul, ps2_X.1, ps2_X.2.1]
  ring

theorem mix1 {k : Type} [Field k] (A : MvPolynomial (Fin 3) k) :
    ∃ f g : MvPolynomial (Fin 3) k, ps1 A = ps2 (rho A) + ps1 f * yy 0 + ps1 g * yy 1 := by
  obtain ⟨f, g, hfg⟩ := Ideal.mem_span_pair.mp (subrho A)
  refine ⟨f, g, ?_⟩
  have hA : A = rho A + (f * X 0 + g * X 1) := by
    rw [hfg]
    ring
  have h1 : ps1 (rho A) = ps2 (rho A) := AlgHom.congr_fun p12rho A
  conv_lhs => rw [hA]
  rw [map_add, h1, map_add, map_mul, map_mul, ps1_X.1, ps1_X.2.1]
  ring

theorem dec {k : Type} [Field k] (u : SR k) :
    ∃ A B : MvPolynomial (Fin 3) k, u = ps1 A + ps2 B := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective u
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a, 0, ?_⟩
    simp only [map_zero, add_zero, ps1, aeval_C]
    rfl
  | add p q h1 h2 =>
    obtain ⟨A, B, h1⟩ := h1
    obtain ⟨A', B', h2⟩ := h2
    exact ⟨A + A', B + B', by rw [map_add, h1, h2, map_add, map_add]; ring⟩
  | mul_X p n h =>
    obtain ⟨A, B, h⟩ := h
    have hy : ∀ i, Ideal.Quotient.mk (srIdeal k) (X i) = (yy i : SR k) := fun i => rfl
    rw [map_mul, h, hy]
    obtain ⟨f, g, hB⟩ := mix2 B
    obtain ⟨f', g', hA⟩ := mix1 A
    fin_cases n
    · refine ⟨A * X 0 + rho B * X 0, 0, ?_⟩
      simp only [Fin.zero_eta, Fin.isValue]
      rw [map_add, map_mul, map_mul, map_zero, ps1_X.1, hB]
      linear_combination (-(ps2 f)) * (rel03 (k := k)) + (-(ps2 g)) * (rel04 (k := k))
    · refine ⟨A * X 1 + rho B * X 1, 0, ?_⟩
      simp only [Fin.mk_one, Fin.isValue]
      rw [map_add, map_mul, map_mul, map_zero, ps1_X.2.1, hB]
      linear_combination (-(ps2 f)) * (rel13 (k := k)) + (-(ps2 g)) * (rel14 (k := k))
    · refine ⟨A * X 2, B * X 2, ?_⟩
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [map_mul, map_mul, ps1_X.2.2, ps2_X.2.2]
      ring
    · refine ⟨0, -((rho A + B) * X 0), ?_⟩
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [map_zero, map_neg, map_mul, map_add, ps2_X.1, hA]
      linear_combination (ps1 f') * (rel03 (k := k)) + (ps1 g') * (rel13 (k := k))
    · refine ⟨0, -((rho A + B) * X 1), ?_⟩
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [map_zero, map_neg, map_mul, map_add, ps2_X.2.1, hA]
      linear_combination (ps1 f') * (rel04 (k := k)) + (ps1 g') * (rel14 (k := k))

theorem face_inj {k : Type} [Field k] (u : SR k) (h1 : face1 u = 0) (h2 : face2 u = 0) :
    u = 0 := by
  obtain ⟨A, B, rfl⟩ := dec u
  have a1 := AlgHom.congr_fun f1ps1 A
  have a2 := AlgHom.congr_fun f1ps2 B
  have b1 := AlgHom.congr_fun f2ps1 A
  have b2 := AlgHom.congr_fun f2ps2 B
  have r1 := AlgHom.congr_fun rhorho B
  have q1 := AlgHom.congr_fun p12rho B
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at a1 a2 b1 b2 r1 q1
  rw [map_add, a1, a2] at h1
  rw [map_add, b1, b2] at h2
  have hA : A = -rho B := eq_neg_of_add_eq_zero_left h1
  have hB : B = rho B := by
    have : B = -rho A := eq_neg_of_add_eq_zero_right h2
    rw [this, hA, map_neg, r1, neg_neg]
    exact r1.symm
  rw [hA, map_neg, hB, ← q1, r1]
  ring

theorem glue {k : Type} [Field k] (F G : MvPolynomial (Fin 3) k) (h : rho F = rho G) :
    ∃ w : SR k, face1 w = F ∧ face2 w = G := by
  refine ⟨ps1 F + ps2 G - ps1 (rho F), ?_, ?_⟩
  · have a1 := AlgHom.congr_fun f1ps1 F
    have a2 := AlgHom.congr_fun f1ps2 G
    have a3 := AlgHom.congr_fun f1ps1 (rho F)
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at a1 a2 a3
    rw [map_sub, map_add, a1, a2, a3, h]
    ring
  · have b1 := AlgHom.congr_fun f2ps1 F
    have b2 := AlgHom.congr_fun f2ps2 G
    have b3 := AlgHom.congr_fun f2ps1 (rho F)
    have b4 := AlgHom.congr_fun rhorho F
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at b1 b2 b3 b4
    rw [map_sub, map_add, b1, b2, b3, b4]
    ring

theorem lf_ne_zero {k : Type} [Field k] (c : Fin 3 → k) (hc : c ≠ 0) : lf c ≠ 0 := by
  intro h0
  apply hc
  funext j
  have := congrArg (MvPolynomial.coeff (Finsupp.single j 1)) h0
  fin_cases j <;> simpa [lf, MvPolynomial.coeff_X', MvPolynomial.coeff_C_mul,
    Finsupp.single_eq_single_iff] using this

theorem lf_coeff {k : Type} [Field k] (e : Fin 3 → k) (j : Fin 3) :
    coeff (Finsupp.single j 1) (lf e) = e j := by
  fin_cases j <;> simp [lf, MvPolynomial.coeff_X', MvPolynomial.coeff_C_mul,
    Finsupp.single_eq_single_iff]

theorem lf_ne_C {k : Type} [Field k] (e : Fin 3 → k) (he : e ≠ 0) (a : k) : lf e ≠ C a := by
  intro h
  apply he
  funext j
  have := lf_coeff e j
  rw [h, coeff_C] at this
  simp only [Pi.zero_apply]
  rw [← this]
  have hne : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro h0
    have := congrArg (fun m => m j) h0
    simp at this
  simp [hne]

theorem lf_deg {k : Type} [Field k] (e : Fin 3 → k) : (lf e).totalDegree ≤ 1 := by
  unfold lf
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;>
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])

theorem const_of_deg0 {k : Type} [Field k] (f : MvPolynomial (Fin 3) k) (hf : f.totalDegree = 0) :
    ∃ a, f = C a := ⟨_, totalDegree_eq_zero_iff_eq_C.mp hf⟩

theorem lf_irred {k : Type} [Field k] (e : Fin 3 → k) (he : e ≠ 0) : Irreducible (lf e) := by
  rw [irreducible_iff]
  have hne := lf_ne_zero e he
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have h1 : (u.val * u.inv).totalDegree = 0 := by rw [u.val_inv]; simp
    have hu0 : u.val ≠ 0 := u.ne_zero
    have hi0 : u.inv ≠ 0 := (u⁻¹).ne_zero
    rw [totalDegree_mul_of_isDomain hu0 hi0] at h1
    obtain ⟨a, ha⟩ := const_of_deg0 _ (by omega : u.val.totalDegree = 0)
    exact lf_ne_C e he a (by rw [← hu, ha])
  · intro f g hfg
    have hf0 : f ≠ 0 := by rintro rfl; simp at hfg; exact hne hfg
    have hg0 : g ≠ 0 := by rintro rfl; simp at hfg; exact hne hfg
    have hdeg := lf_deg e
    rw [hfg, totalDegree_mul_of_isDomain hf0 hg0] at hdeg
    have hunit : ∀ a : k, C a ≠ (0 : MvPolynomial (Fin 3) k) → IsUnit (C a : MvPolynomial (Fin 3) k) := by
      intro a ha
      have ha' : a ≠ 0 := by rintro rfl; simp at ha
      exact isUnit_iff_exists_inv.mpr ⟨C a⁻¹, by rw [← C_mul, mul_inv_cancel₀ ha', C_1]⟩
    by_cases hfd : f.totalDegree = 0
    · left
      obtain ⟨a, ha⟩ := const_of_deg0 f hfd
      rw [ha] at hf0 ⊢
      exact hunit a hf0
    · right
      obtain ⟨a, ha⟩ := const_of_deg0 g (by omega)
      rw [ha] at hg0 ⊢
      exact hunit a hg0

theorem lf_dvd {k : Type} [Field k] (c d : Fin 3 → k)
    (hcd : ∀ s t : k, (∀ j, s * c j + t * d j = 0) → s = 0 ∧ t = 0)
    (F P : MvPolynomial (Fin 3) k) (h : lf d * F = lf c * P) : lf c ∣ F := by
  have hc : c ≠ 0 := by
    intro hc0
    have := hcd 1 0 (by intro j; simp [hc0])
    simp at this
  have hd : d ≠ 0 := by
    intro hd0
    have := hcd 0 1 (by intro j; simp [hd0])
    simp at this
  have hp : Prime (lf c) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (lf_irred c hc)
  have hdv : lf c ∣ lf d * F := ⟨P, h⟩
  rcases hp.dvd_or_dvd hdv with h1 | h1
  · exfalso
    obtain ⟨g, hg⟩ := h1
    have hg0 : g ≠ 0 := by
      rintro rfl
      simp at hg
      exact lf_ne_zero d hd hg
    have hdeg := lf_deg d
    rw [hg, totalDegree_mul_of_isDomain (lf_ne_zero c hc) hg0] at hdeg
    have hcd0 : (lf c).totalDegree ≠ 0 := by
      intro h0
      obtain ⟨a, ha⟩ := const_of_deg0 _ h0
      exact lf_ne_C c hc a ha
    obtain ⟨a, ha⟩ := const_of_deg0 g (by omega)
    rw [ha] at hg
    have key := hcd a (-1) (by
      intro j
      have h2 := lf_coeff d j
      rw [hg, mul_comm, coeff_C_mul, lf_coeff] at h2
      rw [← h2]
      ring)
    exact absurd key.2 (by norm_num)
  · exact h1

/-! Regularity of linear forms -/

theorem reg_form {k : Type} [Field k] (c : Fin 3 → k) (hc : c ≠ 0) :
    IsSMulRegular (SR k) (formImage c) := by
  intro u u' h
  simp only [smul_eq_mul] at h
  have h' : formImage c * (u - u') = 0 := by rw [mul_sub, h, sub_self]
  have e1 : face1 (u - u') = 0 := by
    have := congrArg face1 h'
    rw [map_mul, face1_form, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (lf_ne_zero c hc)
  have e2 : face2 (u - u') = 0 := by
    have := congrArg face2 h'
    rw [map_mul, face2_form, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (lf_ne_zero c hc)
  exact sub_eq_zero.mp (face_inj _ e1 e2)

theorem reg_form2 {k : Type} [Field k] (c d : Fin 3 → k)
    (hcd : ∀ s t : k, (∀ j, s * c j + t * d j = 0) → s = 0 ∧ t = 0)
    (h3 : c 2 ≠ 0 ∨ d 2 ≠ 0) (u w : SR k) (h : formImage d * u = formImage c * w) :
    ∃ w', u = formImage c * w' := by
  have hc : c ≠ 0 := by
    intro hc0
    have := hcd 1 0 (by intro j; simp [hc0])
    simp at this
  have hl := lf_ne_zero c hc
  have e1 := congrArg face1 h
  rw [map_mul, map_mul, face1_form, face1_form] at e1
  have e2 := congrArg face2 h
  rw [map_mul, map_mul, face2_form, face2_form] at e2
  obtain ⟨F', hF'⟩ := lf_dvd c d hcd _ _ e1
  obtain ⟨G', hG'⟩ := lf_dvd c d hcd _ _ e2
  have hw1 : face1 w = lf d * F' := by
    rw [hF'] at e1
    apply mul_left_cancel₀ hl
    rw [← e1]
    ring
  have hw2 : face2 w = lf d * G' := by
    rw [hG'] at e2
    apply mul_left_cancel₀ hl
    rw [← e2]
    ring
  have hr1 := rho_face u
  rw [hF', hG', map_mul, map_mul, rho_lf] at hr1
  have hr2 := rho_face w
  rw [hw1, hw2, map_mul, map_mul, rho_lf] at hr2
  have hFG : rho F' = rho G' := by
    rcases h3 with h3 | h3
    · exact mul_left_cancel₀ (mul_ne_zero (by simpa using h3) (X_ne_zero _)) hr1
    · exact mul_left_cancel₀ (mul_ne_zero (by simpa using h3) (X_ne_zero _)) hr2
  obtain ⟨w', hw1', hw2'⟩ := glue F' G' hFG
  refine ⟨w', ?_⟩
  have := face_inj (u - formImage c * w')
    (by rw [map_sub, map_mul, face1_form, hw1', hF', sub_self])
    (by rw [map_sub, map_mul, face2_form, hw2', hG', sub_self])
  exact sub_eq_zero.mp this

end OMA.S_mo_504129.Pf

open OMA.S_mo_504129 OMA.S_mo_504129.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_504129.main := by
  intro k _ m v hli
  have hm := m_le_three m v hli
  interval_cases m
  · have hl : (List.ofFn fun i : Fin 0 => formImage (v i)) = [] := by simp
    rw [hl]
    have := sr_nontrivial (k := k)
    exact iff_of_true reg_nil (locus0 v)
  · have h0 : v 0 ≠ 0 := hli.ne_zero 0
    have hl : (List.ofFn fun i : Fin 1 => formImage (v i)) = [formImage (v 0)] := by
      simp [List.ofFn_succ]
    rw [hl]
    refine iff_of_true (reg_one _ (reg_form _ h0) ?_) (locus1 v h0)
    exact span_forms_ne_top _ (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨_, hx⟩)
  · have h0 : v 0 ≠ 0 := hli.ne_zero 0
    have hl : (List.ofFn fun i : Fin 2 => formImage (v i)) =
        [formImage (v 0), formImage (v 1)] := by
      simp [List.ofFn_succ]
    rw [hl, locus2 v hli]
    have hind := indep2 v hli
    constructor
    · intro hreg
      by_contra hcon
      push Not at hcon
      obtain ⟨hc, hd⟩ := hcon
      have hpq := c01_ne (v 0) h0 hc
      exact not_reg_two _ _ (cc (v 0 0) * yy 0 + cc (v 0 1) * yy 1) []
        ⟨_, id2 (v 0) (v 1) hc hd⟩
        (by
          rintro ⟨w, hw⟩
          exact not_mem_forms _ _ hpq (v 0) (v 0) w 0 (by rw [hw]; ring)) hreg
    · intro h3
      refine reg_two _ _ (reg_form _ h0) (fun u w h => reg_form2 (v 0) (v 1) hind h3 u w h) ?_
      exact span_forms_ne_top _ (by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩)
  · have h0 : v 0 ≠ 0 := hli.ne_zero 0
    have hl : (List.ofFn fun i : Fin 3 => formImage (v i)) =
        [formImage (v 0), formImage (v 1), formImage (v 2)] := by
      simp [List.ofFn_succ]
    rw [hl]
    refine iff_of_false ?_ (fun h => h (locus3 v hli))
    have hind := indep3_01 v hli
    by_cases hcd : v 0 2 = 0 ∧ v 1 2 = 0
    · obtain ⟨hc, hd⟩ := hcd
      have hpq := c01_ne (v 0) h0 hc
      exact not_reg_two _ _ (cc (v 0 0) * yy 0 + cc (v 0 1) * yy 1) [formImage (v 2)]
        ⟨_, id2 (v 0) (v 1) hc hd⟩
        (by
          rintro ⟨w, hw⟩
          exact not_mem_forms _ _ hpq (v 0) (v 0) w 0 (by rw [hw]; ring))
    · have h3 : v 0 2 ≠ 0 ∨ v 1 2 ≠ 0 := by tauto
      have hpq := pq_ne (v 0) (v 1) hind h3
      exact not_reg_three _ _ _ _ ⟨_, _, id3 (v 0) (v 1) (v 2)⟩
        (by
          rintro ⟨w0, w1, hw⟩
          exact not_mem_forms _ _ hpq (v 0) (v 1) w0 w1 hw)
