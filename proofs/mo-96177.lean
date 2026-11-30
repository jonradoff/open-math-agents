import OMAStatements.S_mo_96177
import Mathlib

open OMA.S_mo_96177

namespace Sol96177


namespace W1

theorem mon_mul {k : Type} [Field k] (a b c d : ℤ) :
    (mon a b : Torus k) * mon c d = mon (a + c) (b + d) := by
  unfold mon
  rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]

theorem fst_one {k : Type} [Field k] (a b : ℤ) : (chartOne a b : DualNumber (Torus k)).fst = mon a b := rfl

theorem snd_one {k : Type} [Field k] (a b : ℤ) : (chartOne a b : DualNumber (Torus k)).snd =
    AddMonoidAlgebra.single (a-1,b-1) (b : k) := rfl

theorem fst_two {k : Type} [Field k] (a b : ℤ) : (chartTwo a b : DualNumber (Torus k)).fst = mon a b := rfl

theorem snd_two {k : Type} [Field k] (a b : ℤ) : (chartTwo a b : DualNumber (Torus k)).snd =
    AddMonoidAlgebra.single (a-1,b-1) (-(a : k)) := rfl

theorem dsnd {R : Type} [CommRing R] (x y : DualNumber R) :
    (x * y).snd = x.fst * y.snd + y.fst * x.snd := by
  rw [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    mul_comm x.snd]

theorem step1 {k : Type} [Field k] :
    (TrivSqZeroExt.inl (mon 1 0) * chartOne (-1) 1 : DualNumber (Torus k)).fst = mon 0 1 := by
  rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, fst_one, mon_mul]
  norm_num

theorem step1s {k : Type} [Field k] :
    (TrivSqZeroExt.inl (mon 1 0) * chartOne (-1) 1 : DualNumber (Torus k)).snd =
      AddMonoidAlgebra.single (-1, 0) 1 := by
  rw [dsnd, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, snd_one, mul_zero, add_zero]
  unfold mon
  rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, one_mul]
  norm_num

end W1

theorem prod_fst (k : Type) [Field k] : (liftingProduct k).fst = 1 := by
  unfold liftingProduct multiplyLifts
  rw [TrivSqZeroExt.fst_mul, W1.step1, W1.fst_two, W1.mon_mul]
  norm_num
  rfl

theorem prod_snd (k : Type) [Field k] : (liftingProduct k).snd = mon (-1) (-1) := by
  unfold liftingProduct multiplyLifts
  rw [W1.dsnd, W1.step1, W1.step1s, W1.snd_two, W1.fst_two]
  rw [Int.cast_zero, neg_zero, AddMonoidAlgebra.single_zero, mul_zero, zero_add]
  unfold mon
  rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]
  norm_num

theorem not_cech (k : Type) [Field k] : ¬ IsCechBoundary (mon (-1) (-1) : Torus k) := by
  rintro ⟨f, g, h, hf, hg, hh, he⟩
  have h1 := congrArg (fun x : Torus k => x.coeff (-1, -1)) he
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h1
  rw [hf (-1) (-1) (by norm_num), hg (-1) (-1) (by norm_num), hh (-1) (-1) (by norm_num)] at h1
  unfold mon at h1
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  norm_num at h1

theorem cech_iff (k : Type) [Field k] (m : ℤ) :
    IsCechBoundary (m • (mon (-1) (-1) : Torus k)) ↔ (m : k) = 0 := by
  constructor
  · rintro ⟨f, g, h, hf, hg, hh, he⟩
    have h1 := congrArg (fun x : Torus k => x.coeff (-1, -1)) he
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h1
    rw [hf (-1) (-1) (by norm_num), hg (-1) (-1) (by norm_num), hh (-1) (-1) (by norm_num)] at h1
    unfold mon at h1
    rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      zsmul_one] at h1
    rw [h1, add_zero, add_zero]
  · intro hm
    refine ⟨0, 0, 0, ?_, ?_, ?_, ?_⟩
    · intro a b _
      rfl
    · intro a b _
      rfl
    · intro a b _
      rfl
    · unfold mon
      rw [AddMonoidAlgebra.smul_single, zsmul_one, hm, AddMonoidAlgebra.single_zero, add_zero,
        add_zero]


theorem exists_section (k : Type) [Field k] (B : Type) [CommRing B] [Algebra k B]
    (π : B →ₐ[k] Overlap k) (ι : Overlap k →ₗ[k] B) (hπ : Function.Surjective π)
    (hker : ∀ b, π b = 0 ↔ ∃ a, ι a = b) (hmul : ∀ b a, b * ι a = ι (π b * a)) :
    ∃ s : Overlap k →ₐ[k] B, ∀ a, π (s a) = a := by
  classical
  obtain ⟨b₀, hb₀⟩ := hπ (ratio k)
  obtain ⟨b₁, hb₁⟩ := hπ (algebraMap (Plane k) (Overlap k) (MvPolynomial.X 1))
  have hu : IsUnit (ratio k) := IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨c, hc⟩ := hπ (((hu.unit)⁻¹ : (Overlap k)ˣ) : Overlap k)
  have h1 : π (b₀ * c - 1) = 0 := by
    rw [map_sub, map_mul, hb₀, hc, map_one]
    exact sub_eq_zero.mpr hu.mul_val_inv
  obtain ⟨a, ha⟩ := (hker _).1 h1
  have hπι : π (ι a) = 0 := (hker _).2 ⟨a, rfl⟩
  have hnil : IsNilpotent (ι a) := ⟨2, by rw [pow_two, hmul, hπι, zero_mul, map_zero]⟩
  have hunit : IsUnit (b₀ * c) := by
    have h2 := hnil.isUnit_add_one
    rwa [ha, sub_add_cancel] at h2
  have hb₀u : IsUnit b₀ := isUnit_of_mul_isUnit_left hunit
  let f : Plane k →ₐ[k] B := MvPolynomial.aeval ![b₀, b₁]
  have hf : IsUnit (f (MvPolynomial.X 0)) := by
    simpa [f] using hb₀u
  let s : Overlap k →ₐ[k] B := IsLocalization.Away.liftAlgHom (MvPolynomial.X 0) hf
  refine ⟨s, ?_⟩
  have h : π.comp f = IsScalarTower.toAlgHom k (Plane k) (Overlap k) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [f, hb₀, ratio]
    · simp [f, hb₁]
  have key : ∀ p : Plane k,
      π (s (algebraMap (Plane k) (Overlap k) p)) = algebraMap (Plane k) (Overlap k) p := by
    intro p
    have h3 := AlgHom.congr_fun h p
    simpa [s, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] using h3
  have hcomp : (π.toRingHom).comp (s.toRingHom) = RingHom.id (Overlap k) :=
    IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 0 : Plane k))
      (RingHom.ext fun p => by simpa using key p)
  intro x
  exact RingHom.congr_fun hcomp x

theorem localLift (k : Type) [Field k] : LocalLift.{0,0} k := by
  intro B _ _ π ι hπ hι hker hmul
  obtain ⟨s, hs⟩ := exists_section k B π ι hπ hker hmul
  have hπι : ∀ a, π (ι a) = 0 := fun a => (hker _).2 ⟨a, rfl⟩
  let e₀ : DualNumber (Overlap k) →ₐ[k] B := TrivSqZeroExt.lift s ι
    (fun x y => by rw [hmul, hπι, zero_mul, map_zero])
    (fun r x => by rw [hmul, hs, smul_eq_mul])
    (fun r x => by rw [op_smul_eq_mul, mul_comm (ι x), hmul, hs, mul_comm])
  have he₀ : ∀ x, e₀ x = s x.fst + ι x.snd := fun x => rfl
  have hπe : ∀ x, π (e₀ x) = x.fst := by
    intro x
    rw [he₀, map_add, hs, hπι, add_zero]
  have hinj : Function.Injective e₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hf : x.fst = 0 := by rw [← hπe x, hx, map_zero]
    have hs0 : ι x.snd = 0 := by rw [← hx, he₀, hf, map_zero, zero_add]
    have hsn : x.snd = 0 := (LinearMap.map_eq_zero_iff ι hι).1 hs0
    exact TrivSqZeroExt.ext hf hsn
  have hsurj : Function.Surjective e₀ := by
    intro b
    have h0 : π (b - s (π b)) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨a', ha'⟩ := (hker _).1 h0
    refine ⟨TrivSqZeroExt.inl (π b) + TrivSqZeroExt.inr a', ?_⟩
    rw [map_add, TrivSqZeroExt.lift_apply_inl, TrivSqZeroExt.lift_apply_inr, ha',
      add_sub_cancel]
  let e : DualNumber (Overlap k) ≃ₐ[k] B := AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩
  have hee : ∀ x, e x = e₀ x := fun x => rfl
  have hu : IsUnit (ratio k) := IsLocalization.Away.algebraMap_isUnit _
  refine ⟨e, fun x => by rw [hee, hπe], fun a => ?_, ?_, ?_⟩
  · rw [hee]
    exact TrivSqZeroExt.lift_apply_inr _ _ _ _ _ a
  · rw [hee, he₀, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, map_zero, add_zero]
    exact hu.map s
  · rw [hee, hπe, TrivSqZeroExt.fst_inl]

end Sol96177

theorem OMA.solution : type_of% @OMA.S_mo_96177.main := by
  intro k _
  exact ⟨Sol96177.localLift k, Sol96177.prod_fst k, Sol96177.prod_snd k,
    by rw [Sol96177.prod_snd]; exact Sol96177.not_cech k,
    fun m => by rw [Sol96177.prod_snd]; exact Sol96177.cech_iff k m⟩
