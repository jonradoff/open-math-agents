import OMAStatements.S_mo_451899

open OMA.S_mo_451899

namespace OMA.L451899

theorem zeta_unique (N : ℕ → ℚ) (Z W : PowerSeries ℚ)
    (hZ0 : PowerSeries.coeff 0 Z = 1) (hW0 : PowerSeries.coeff 0 W = 1)
    (hZ : ∀ n : ℕ, (n + 1 : ℚ) * PowerSeries.coeff (n + 1) Z =
      ∑ j ∈ Finset.range (n + 1), N (j + 1) * PowerSeries.coeff (n - j) Z)
    (hW : ∀ n : ℕ, (n + 1 : ℚ) * PowerSeries.coeff (n + 1) W =
      ∑ j ∈ Finset.range (n + 1), N (j + 1) * PowerSeries.coeff (n - j) W) :
    Z = W := by
  ext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [hZ0, hW0]
    | succ n =>
      have hs : ∑ j ∈ Finset.range (n + 1), N (j + 1) * PowerSeries.coeff (n - j) Z =
          ∑ j ∈ Finset.range (n + 1), N (j + 1) * PowerSeries.coeff (n - j) W := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ih (n - j) (by omega)]
      have hne : (n + 1 : ℚ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne ((hZ n).trans (hs.trans (hW n).symm))

theorem coeff_zero_prod {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    PowerSeries.coeff 0 (∏ i, geometricSeries (d i)) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [geometricSeries]

namespace RecAux

lemma shift (d : ℕ) (hd : 0 < d) :
    (PowerSeries.X : PowerSeries ℚ) ^ d * geometricSeries d = geometricSeries d - 1 := by
  ext m
  rw [PowerSeries.coeff_X_pow_mul', map_sub]
  simp only [geometricSeries, PowerSeries.coeff_mk]
  by_cases hm : m = 0
  · subst m
    simp [Nat.not_le.mpr hd]
  · simp only [PowerSeries.coeff_one, if_neg hm, sub_zero]
    by_cases hle : d ≤ m
    · rw [if_pos hle]
      have hv : d ∣ m - d ↔ d ∣ m := Nat.dvd_sub_iff_left hle (dvd_refl d)
      simp only [hv]
    · rw [if_neg hle, if_neg]
      intro h
      exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h)

lemma factor (d : ℕ) (hd : 0 < d) :
    PowerSeries.X * PowerSeries.derivative ℚ (geometricSeries d) =
      (PowerSeries.C (d : ℚ) * (geometricSeries d - 1)) * geometricSeries d := by
  have hs := shift d hd
  have hi : geometricSeries d * (1 - (PowerSeries.X : PowerSeries ℚ) ^ d) = 1 := by
    calc
      _ = geometricSeries d - (PowerSeries.X : PowerSeries ℚ) ^ d * geometricSeries d := by ring
      _ = 1 := by rw [hs]; ring
  have he := (PowerSeries.derivative ℚ).leibniz_of_mul_eq_one hi
  simp only [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow,
    PowerSeries.derivative_X, smul_eq_mul, mul_one, zero_sub, nsmul_eq_mul] at he
  have hp : (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X ^ (d - 1) = PowerSeries.X ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hc : (d : PowerSeries ℚ) = PowerSeries.C (d : ℚ) := by simp
  rw [he, hc]
  calc
    _ = PowerSeries.C (d : ℚ) *
        ((PowerSeries.X : PowerSeries ℚ) * PowerSeries.X ^ (d - 1)) *
        geometricSeries d * geometricSeries d := by ring
    _ = _ := by
      rw [hp, mul_assoc (PowerSeries.C (d : ℚ)) (PowerSeries.X ^ d) (geometricSeries d), hs]

lemma product {ι : Type*} (s : Finset ι) (d : ι → ℕ) (hd : ∀ i, 0 < d i) :
    PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, geometricSeries (d i)) =
      (∑ i ∈ s, PowerSeries.C (d i : ℚ) * (geometricSeries (d i) - 1)) *
        ∏ i ∈ s, geometricSeries (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    calc
      _ = geometricSeries (d a) *
          (PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, geometricSeries (d i))) +
          (PowerSeries.X * PowerSeries.derivative ℚ (geometricSeries (d a))) *
            (∏ i ∈ s, geometricSeries (d i)) := by ring
      _ = _ := by rw [ih, factor (d a) (hd a)]; ring

lemma coeff_aux (d m : ℕ) (hm : 0 < m) :
    PowerSeries.coeff m (PowerSeries.C (d : ℚ) * (geometricSeries d - 1)) =
      ((if d ∣ m then d else 0 : ℕ) : ℚ) := by
  rw [PowerSeries.coeff_C_mul]
  simp [geometricSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one, hm.ne']

end RecAux

theorem rec_prod {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    (n + 1 : ℚ) * PowerSeries.coeff (n + 1) (∏ i, geometricSeries (d i)) =
      ∑ j ∈ Finset.range (n + 1),
        ((∑ i, if d i ∣ (j + 1) then d i else 0 : ℕ) : ℚ) *
          PowerSeries.coeff (n - j) (∏ i, geometricSeries (d i)) := by
  classical
  have he := congrArg (PowerSeries.coeff (n + 1))
    (RecAux.product Finset.univ d hd)
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  rw [Finset.sum_range_succ'] at he
  have hz : PowerSeries.coeff 0
      (∑ i, PowerSeries.C (d i : ℚ) * (geometricSeries (d i) - 1)) = 0 := by
    simp only [map_sum, PowerSeries.coeff_C_mul, map_sub, geometricSeries,
      PowerSeries.coeff_mk, dvd_zero, if_true, PowerSeries.coeff_zero_one,
      sub_self, mul_zero, Finset.sum_const_zero]
  simp only [hz, zero_mul, add_zero] at he
  rw [mul_comm] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_sub_add_right]
  congr 1
  simp only [map_sum, RecAux.coeff_aux _ _ (Nat.succ_pos j), Nat.cast_sum]


theorem prod_eq_geom_one {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i) :
    (∏ i, geometricSeries (d i)) = geometricSeries 1 ↔ ∃ i0, d i0 = 1 ∧ ∀ i, i = i0 := by
  classical
  constructor
  · intro hp
    have hr (n : ℕ) : (n + 1 : ℚ) =
        ∑ j ∈ Finset.range (n + 1),
          ((∑ i, if d i ∣ (j + 1) then d i else 0 : ℕ) : ℚ) := by
      have h := rec_prod d hd n
      rw [hp] at h
      simpa [geometricSeries] using h
    have hNq (n : ℕ) :
        ((∑ i, if d i ∣ (n + 1) then d i else 0 : ℕ) : ℚ) = 1 := by
      cases n with
      | zero => simpa using (hr 0).symm
      | succ n =>
        have h1 := hr (n + 1)
        have h0 := hr n
        rw [Finset.sum_range_succ] at h1
        simp only [Nat.cast_add, Nat.cast_one] at h1
        linarith
    have hN (n : ℕ) :
        (∑ i, if d i ∣ (n + 1) then d i else 0 : ℕ) = 1 := by
      exact_mod_cast hNq n
    have hdi (i : ι) : d i = 1 := by
      have hb : d i ≤ ∑ j, if d j ∣ d i then d j else 0 := by
        calc
          d i = (if d i ∣ d i then d i else 0) := by simp
          _ ≤ ∑ j, if d j ∣ d i then d j else 0 :=
            Finset.single_le_sum (f := fun j => if d j ∣ d i then d j else 0)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      have hs := hN (d i - 1)
      have he : d i - 1 + 1 = d i := Nat.sub_add_cancel (hd i)
      rw [he] at hs
      have hpos := hd i
      omega
    have hc : (Finset.univ : Finset ι).card = 1 := by
      simpa [hdi] using hN 0
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc
    refine ⟨i0, hdi i0, ?_⟩
    intro i
    have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
    rw [hi0] at hi
    exact Finset.mem_singleton.mp hi
  · rintro ⟨i0, hd0, hall⟩
    have hu : (Finset.univ : Finset ι) = {i0} := by
      ext i
      simp [hall i]
    rw [hu, Finset.prod_singleton, hd0]

section alg

variable (p : ℕ) [Fact p.Prime]

theorem count_field (K : Type*) [Field K] [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K]
    (n : ℕ) :
    Nat.card {g : K →ₐ[ZMod p] AlgebraicClosure (ZMod p) // ∀ b : K, g b ^ (p ^ n) = g b} =
      if Module.finrank (ZMod p) K ∣ n then Module.finrank (ZMod p) K else 0 := by
  haveI : Finite K := Module.finite_of_finite (ZMod p)
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ Module.finrank (ZMod p) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  split_ifs with h
  · have hall : ∀ g : K →ₐ[ZMod p] AlgebraicClosure (ZMod p), ∀ b : K, g b ^ (p ^ n) = g b := by
      intro g b
      obtain ⟨k, hk⟩ := h
      rw [← map_pow, hk, pow_mul, ← hcard, FiniteField.pow_card_pow]
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), ← Fintype.card_eq_nat_card, AlgHom.card]
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨g, hg⟩
    apply h
    have hK : ∀ b : K, b ^ (p ^ n) = b := by
      intro b
      apply g.toRingHom.injective
      simpa [map_pow] using hg b
    have h1 : FiniteField.frobeniusAlgHom (ZMod p) K ^ n = 1 := by
      ext b
      simp_rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply,
        ZMod.card]
      exact hK b
    rw [← FiniteField.orderOf_frobeniusAlgHom (ZMod p) K]
    exact orderOf_dvd_of_pow_eq_one h1

theorem finite_field_homs (K : Type*) [Field K] [Algebra (ZMod p) K]
    [FiniteDimensional (ZMod p) K] :
    Finite (K →ₐ[ZMod p] AlgebraicClosure (ZMod p)) := by
  infer_instance

theorem prime_max (A : Type*) [CommRing A] [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A]
    (J : Ideal A) (hJ : J.IsPrime) : J.IsMaximal := by
  haveI : Finite A := Module.finite_of_finite (ZMod p)
  haveI : Finite (A ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  exact Ideal.Quotient.maximal_of_isField J (Finite.isField_of_domain (A ⧸ J))

theorem ker_max (A : Type*) [CommRing A] [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A]
    (f : A →ₐ[ZMod p] AlgebraicClosure (ZMod p)) : (RingHom.ker f).IsMaximal := by
  exact prime_max p A _ (RingHom.ker_isPrime f)

theorem finite_closed (A : Type*) [CommRing A] [Algebra (ZMod p) A]
    [FiniteDimensional (ZMod p) A] : Finite (ClosedPoint A) := by
  haveI : Finite A := Module.finite_of_finite (ZMod p)
  haveI : Finite (Ideal A) :=
    Finite.of_injective (fun I : Ideal A => (I : Set A)) SetLike.coe_injective
  exact Subtype.finite

theorem degree_pos (A : Type*) [CommRing A] [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A]
    (x : ClosedPoint A) : 0 < pointDegree p x := by
  haveI : x.val.IsMaximal := x.2
  haveI : Nontrivial (A ⧸ x.val) := inferInstance
  haveI : Module.Finite (ZMod p) (A ⧸ x.val) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (ZMod p) x.val).toLinearMap
      (Ideal.Quotient.mkₐ_surjective (ZMod p) x.val)
  unfold pointDegree
  exact Module.finrank_pos

theorem fiber_card (A : Type*) [CommRing A] [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A]
    (n : ℕ) (x : ClosedPoint A) :
    Nat.card {s : {f : A →ₐ[ZMod p] AlgebraicClosure (ZMod p) // ∀ a : A, f a ^ (p ^ n) = f a} //
        (⟨RingHom.ker s.1, ker_max p A s.1⟩ : ClosedPoint A) = x} =
      if pointDegree p x ∣ n then pointDegree p x else 0 := by
  classical
  haveI : x.val.IsMaximal := x.property
  letI : Field (A ⧸ x.val) := Ideal.Quotient.field x.val
  letI : FiniteDimensional (ZMod p) (A ⧸ x.val) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (ZMod p) x.val).toLinearMap
      (Ideal.Quotient.mkₐ_surjective (ZMod p) x.val)
  let F := {s : {f : A →ₐ[ZMod p] AlgebraicClosure (ZMod p) //
      ∀ a : A, f a ^ (p ^ n) = f a} //
      (⟨RingHom.ker s.1, ker_max p A s.1⟩ : ClosedPoint A) = x}
  let G := {g : A ⧸ x.val →ₐ[ZMod p] AlgebraicClosure (ZMod p) //
      ∀ b : A ⧸ x.val, g b ^ (p ^ n) = g b}
  let descend (s : F) : A ⧸ x.val →ₐ[ZMod p] AlgebraicClosure (ZMod p) :=
    Ideal.Quotient.liftₐ x.val s.1.1 (by
      intro a ha
      have hk : RingHom.ker s.1.1 = x.val := congrArg Subtype.val s.2
      rw [← hk] at ha
      exact ha)
  let e : F ≃ G :=
    { toFun := fun s => ⟨descend s, by
        intro b
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective (ZMod p) x.val b
        exact s.1.2 a⟩
      invFun := fun g => ⟨⟨g.1.comp (Ideal.Quotient.mkₐ (ZMod p) x.val), by
        intro a
        exact g.2 ((Ideal.Quotient.mkₐ (ZMod p) x.val) a)⟩, by
        apply Subtype.ext
        ext a
        change g.1 (Ideal.Quotient.mk x.val a) = 0 ↔ a ∈ x.val
        constructor
        · intro h
          apply Ideal.Quotient.eq_zero_iff_mem.mp
          apply g.1.injective
          change g.1 (Ideal.Quotient.mk x.val a) = g.1 0
          exact h.trans (map_zero g.1).symm
        · intro h
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]⟩
      left_inv := by
        intro s
        apply Subtype.ext
        apply Subtype.ext
        apply AlgHom.ext
        intro a
        rfl
      right_inv := by
        intro g
        apply Subtype.ext
        apply AlgHom.ext
        intro b
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective (ZMod p) x.val b
        rfl }
  calc
    Nat.card F = Nat.card G := Nat.card_congr e
    _ = if pointDegree p x ∣ n then pointDegree p x else 0 :=
      count_field p (A ⧸ x.val) n

theorem count_main (A : Type*) [CommRing A] [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A]
    (n : ℕ) :
    rationalPointCount p A n =
      ∑ᶠ x : ClosedPoint A, if pointDegree p x ∣ n then pointDegree p x else 0 := by
  haveI := finite_closed p A
  letI : Fintype (ClosedPoint A) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  unfold rationalPointCount
  let φ : {f : A →ₐ[ZMod p] AlgebraicClosure (ZMod p) // ∀ a : A, f a ^ (p ^ n) = f a} →
      ClosedPoint A := fun s => ⟨RingHom.ker s.1, ker_max p A s.1⟩
  have hfib : ∀ x : ClosedPoint A, Finite {s // φ s = x} := by
    intro x
    have hF : Finite ((A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p)) := by
      haveI : x.val.IsMaximal := x.2
      letI := Ideal.Quotient.field x.val
      haveI : FiniteDimensional (ZMod p) (A ⧸ x.val) :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ (ZMod p) x.val).toLinearMap
          (Ideal.Quotient.mkₐ_surjective (ZMod p) x.val)
      exact finite_field_homs p (A ⧸ x.val)
    refine Finite.of_injective (β := (A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p))
      (fun s : {s // φ s = x} => Ideal.Quotient.liftₐ x.val s.1.1 (fun a ha => by
        have hx : x.val = RingHom.ker s.1.1 := congrArg Subtype.val s.2.symm
        rw [hx] at ha
        exact ha)) ?_
    intro s t hst
    apply Subtype.ext
    apply Subtype.ext
    ext a
    have := congrArg (fun g : (A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p) =>
      g (Ideal.Quotient.mk x.val a)) hst
    exact this
  haveI : ∀ x : ClosedPoint A, Finite {s // φ s = x} := hfib
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv φ), Nat.card_sigma]
  exact Finset.sum_congr rfl fun x _ => fiber_card p A n x

theorem bridge (A : Type*) [CommRing A] [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A] :
    (∃ x0 : ClosedPoint A, pointDegree p x0 = 1 ∧ ∀ x, x = x0) ↔
      Nonempty ((A ⧸ (⊥ : Ideal A).radical) ≃ₐ[ZMod p] ZMod p) := by
  constructor
  · rintro ⟨x0, hd, hx⟩
    haveI : x0.val.IsMaximal := x0.property
    have hr : (⊥ : Ideal A).radical = x0.val := by
      apply le_antisymm
      · exact x0.property.isPrime.radical_le_iff.mpr bot_le
      · rw [Ideal.radical_eq_sInf]
        apply le_sInf
        intro J hJ
        have hEq : (⟨J, prime_max p A J hJ.2⟩ : ClosedPoint A) = x0 := hx _
        exact le_of_eq (congrArg Subtype.val hEq).symm
    have hb : Function.Bijective (Algebra.ofId (ZMod p) (A ⧸ x0.val)) := by
      constructor
      · exact (algebraMap (ZMod p) (A ⧸ x0.val)).injective
      · intro w
        obtain ⟨c, hc⟩ :=
          (finrank_eq_one_iff_of_nonzero' (K := ZMod p)
            (1 : A ⧸ x0.val) one_ne_zero).mp hd w
        exact ⟨c, by simpa only [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] using hc⟩
    exact ⟨(Ideal.quotientEquivAlgOfEq (ZMod p) hr).trans
      (AlgEquiv.ofBijective (Algebra.ofId (ZMod p) (A ⧸ x0.val)) hb).symm⟩
  · rintro ⟨e⟩
    have hm : (⊥ : Ideal A).radical.IsMaximal :=
      Ideal.Quotient.maximal_of_isField _ (MulEquiv.isField (Field.toIsField (ZMod p)) e.toMulEquiv)
    refine ⟨⟨(⊥ : Ideal A).radical, hm⟩, ?_, ?_⟩
    · change Module.finrank (ZMod p) (A ⧸ (⊥ : Ideal A).radical) = 1
      rw [e.toLinearEquiv.finrank_eq]
      exact Module.finrank_self (ZMod p)
    · intro x
      apply Subtype.ext
      exact (hm.eq_of_le x.property.ne_top
        (x.property.isPrime.radical_le_iff.mpr bot_le)).symm

end alg

end OMA.L451899

open OMA.L451899

theorem OMA.solution : type_of% @OMA.S_mo_451899.main := by
  refine ⟨fun p _ A _ _ _ => ?_, fun s hs => riemannZeta_eulerProduct_hasProd hs⟩
  haveI := finite_closed p A
  letI : Fintype (ClosedPoint A) := Fintype.ofFinite _
  have hcp : closedPointProduct p A =
      ∏ x : ClosedPoint A, geometricSeries (pointDegree p x) := by
    unfold closedPointProduct
    exact finprod_eq_prod_of_fintype _
  have hN : ∀ m : ℕ, (rationalPointCount p A m : ℚ) =
      ((∑ x : ClosedPoint A, if pointDegree p x ∣ m then pointDegree p x else 0 : ℕ) : ℚ) := by
    intro m
    rw [count_main, finsum_eq_sum_of_fintype]
  refine ⟨finite_closed p A, fun n _ => count_main p A n, fun Z => ?_, ?_⟩
  · constructor
    · rintro ⟨h0, h1⟩
      rw [hcp]
      refine zeta_unique (fun m => (rationalPointCount p A m : ℚ)) Z _ h0
        (coeff_zero_prod _) h1 ?_
      intro n
      rw [rec_prod _ (degree_pos p A) n]
      simp only [hN]
    · rintro rfl
      rw [hcp]
      refine ⟨coeff_zero_prod _, fun n => ?_⟩
      rw [rec_prod _ (degree_pos p A) n]
      simp only [hN]
  · rw [hcp, prod_eq_geom_one _ (degree_pos p A)]
    exact bridge p A
