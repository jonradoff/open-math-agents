import OMAStatements.S_mo_194573
import Mathlib

namespace OMA.P_mo_194573

open Matrix OMA.S_mo_194573

/-- The field with eight elements. -/
abbrev F := GaloisField 2 3

/-- The witness group `SL(2, 8)`, which is isomorphic to `PSL(2, 8)`. -/
abbrev G := Matrix.SpecialLinearGroup (Fin 2) F

lemma two_eq : (2 : F) = 0 := by
  have := CharP.cast_eq_zero F 2
  exact_mod_cast this

lemma sq_one {p : F} (h : p * p = 1) : p = 1 := by
  have h' : (p - 1) ^ 2 = 0 := by linear_combination h + (1 - p) * two_eq
  have := (pow_eq_zero_iff two_ne_zero).mp h'
  linear_combination this

lemma frob (z : F) : z ^ 8 = z := by
  have := Fintype.ofFinite F
  have hc : Fintype.card F = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by norm_num)]
    norm_num
  have := FiniteField.pow_card z
  rwa [hc] at this

/-- `z² + z + 1` has no root in the field with eight elements. -/
lemma no_root (z : F) (hz : z ^ 2 + z + 1 = 0) : False := by
  have h3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have h22 : z ^ 2 = z := by linear_combination frob z - z ^ 2 * (z ^ 3 + 1) * h3
  have h10 : (1 : F) = 0 := by linear_combination hz - h22 - z * two_eq
  exact one_ne_zero h10

/-- The matrix computation: a non-identity involution `T` cannot commute with its conjugate
`Y = X T X⁻¹` by `X = [[0,1],[1,1]]`. -/
lemma key (T Y : Matrix (Fin 2) (Fin 2) F) (hTT : T * T = 1)
    (hYX : Y * !![0, 1; 1, 1] = !![0, 1; 1, 1] * T) (hTY : T * Y = Y * T) (hT1 : T ≠ 1) :
    False := by
  have e1 : T 0 0 * T 0 0 + T 0 1 * T 1 0 = 1 := by
    have := congrFun (congrFun hTT 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have e2 : T 0 0 * T 0 1 + T 0 1 * T 1 1 = 0 := by
    have := congrFun (congrFun hTT 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have e3 : T 1 0 * T 0 0 + T 1 1 * T 1 0 = 0 := by
    have := congrFun (congrFun hTT 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have e4 : T 1 0 * T 0 1 + T 1 1 * T 1 1 = 1 := by
    have := congrFun (congrFun hTT 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have f1 : Y 0 1 = T 1 0 := by
    have := congrFun (congrFun hYX 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have f3 : Y 1 1 = T 0 0 + T 1 0 := by
    have := congrFun (congrFun hYX 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have f4 : Y 1 0 + Y 1 1 = T 0 1 + T 1 1 := by
    have := congrFun (congrFun hYX 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have g1 : T 0 0 * Y 0 0 + T 0 1 * Y 1 0 = Y 0 0 * T 0 0 + Y 0 1 * T 1 0 := by
    have := congrFun (congrFun hTY 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have hs : T 1 1 = T 0 0 := by
    by_contra hne
    have hps : T 0 0 + T 1 1 ≠ 0 := by
      intro h
      apply hne
      linear_combination h - T 0 0 * two_eq
    have hq : T 0 1 = 0 := by
      have : T 0 1 * (T 0 0 + T 1 1) = 0 := by linear_combination e2
      exact (mul_eq_zero.mp this).resolve_right hps
    have hr : T 1 0 = 0 := by
      have : T 1 0 * (T 0 0 + T 1 1) = 0 := by linear_combination e3
      exact (mul_eq_zero.mp this).resolve_right hps
    have hp1 : T 0 0 = 1 := sq_one (by linear_combination e1 - T 1 0 * hq)
    have hs1 : T 1 1 = 1 := sq_one (by linear_combination e4 - T 1 0 * hq)
    apply hps
    rw [hp1, hs1]
    linear_combination two_eq
  have hquad : T 0 1 ^ 2 + T 0 1 * T 1 0 + T 1 0 ^ 2 = 0 := by
    linear_combination g1 - T 0 1 * f4 + T 0 1 * f3 + T 1 0 * f1 - T 0 1 * hs +
      (T 0 1 * T 1 0 + T 1 0 ^ 2) * two_eq
  by_cases hr : T 1 0 = 0
  · have hq : T 0 1 = 0 := by
      have : T 0 1 ^ 2 = 0 := by linear_combination hquad - (T 0 1 + T 1 0) * hr
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have hp1 : T 0 0 = 1 := sq_one (by linear_combination e1 - T 1 0 * hq)
    apply hT1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hp1, hq, hr, hs]
  · have hri : T 1 0 * (T 1 0)⁻¹ = 1 := mul_inv_cancel₀ hr
    apply no_root (T 0 1 * (T 1 0)⁻¹)
    linear_combination ((T 1 0)⁻¹) ^ 2 * hquad -
      (T 0 1 * (T 1 0)⁻¹ + 1 + T 1 0 * (T 1 0)⁻¹) * hri

/-- The element of order three. -/
noncomputable def xG : G := ⟨!![0, 1; 1, 1], by rw [Matrix.det_fin_two_of]; linear_combination -two_eq⟩

lemma xG_coe : (xG : Matrix (Fin 2) (Fin 2) F) = !![0, 1; 1, 1] := rfl

/-- A unipotent element, used to show that `G` is not abelian. -/
noncomputable def uG : G := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

lemma uG_coe : (uG : Matrix (Fin 2) (Fin 2) F) = !![1, 1; 0, 1] := rfl

lemma xG_pow : xG ^ 3 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  show (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) F) ^ 3 = 1
  rw [pow_succ, pow_two, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
  have h : (1 : F) + 1 = 0 := by linear_combination two_eq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h]

lemma xG_ne : xG ≠ 1 := by
  intro h
  have := congrArg (fun g : G => (g : Matrix (Fin 2) (Fin 2) F) 0 0) h
  simp [xG] at this

lemma xG_uG : xG * uG ≠ uG * xG := by
  intro h
  have := congrArg (fun g : G => (g : Matrix (Fin 2) (Fin 2) F) 0 0) h
  simp only [Matrix.SpecialLinearGroup.coe_mul, xG_coe, uG_coe] at this
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

lemma center_eq_bot : Subgroup.center G = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [Subgroup.mem_bot]
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  rw [Fintype.card_fin] at hr
  have hr1 : r = 1 := sq_one (by rw [← pow_two]; exact hr)
  apply Subtype.ext
  rw [← hrA, hr1, map_one, Matrix.SpecialLinearGroup.coe_one]

lemma G_simple : IsSimpleGroup G := by
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
      (by rw [GaloisField.card 2 3 (by norm_num)]; norm_num)
  exact (((QuotientGroup.quotientMulEquivOfEq center_eq_bot).trans
    QuotientGroup.quotientBot).symm).isSimpleGroup

lemma G_finite : Finite G :=
  Finite.of_injective (fun A : G => (A : Matrix (Fin 2) (Fin 2) F)) Subtype.val_injective

/-- No nontrivial 2-subgroup is normalized by `xG`. -/
lemma no_normalized (P : Subgroup G) (hP : IsPGroup 2 P) (hPb : P ≠ ⊥) :
    xG ∉ Subgroup.normalizer (P : Set G) := by
  intro hxN
  have : Finite G := G_finite
  have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hPb
  have hC : Nontrivial (Subgroup.center P) := hP.center_nontrivial
  obtain ⟨n, hn, hcard⟩ := (hP.to_subgroup (Subgroup.center P)).nontrivial_iff_card.mp hC
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' 2
    (by rw [hcard]; exact dvd_pow_self 2 (by omega))
  set t : G := ((c : P) : G) with ht
  have hc2 : c ^ 2 = 1 := by
    have := pow_orderOf_eq_one c
    rwa [hc] at this
  have ht2 : t * t = 1 := by
    have := congrArg (fun z : Subgroup.center P => ((z : P) : G)) hc2
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one] at this
    rw [ht, ← pow_two]
    exact this
  have ht1 : t ≠ 1 := by
    intro h
    have hc1 : c = 1 := Subtype.ext (Subtype.ext h)
    rw [hc1, orderOf_one] at hc
    omega
  have htP : t ∈ P := (c : P).2
  have hcomm : ∀ y ∈ P, y * t = t * y := by
    intro y hy
    have := Subgroup.mem_center_iff.mp c.2 ⟨y, hy⟩
    exact congrArg Subtype.val this
  set y : G := xG * t * xG⁻¹ with hydef
  have hyP : y ∈ P := (Subgroup.mem_normalizer_iff.mp hxN t).mp htP
  have hyx : y * xG = xG * t := by rw [hydef, inv_mul_cancel_right]
  have hty : t * y = y * t := (hcomm y hyP).symm
  apply key (t : Matrix (Fin 2) (Fin 2) F) (y : Matrix (Fin 2) (Fin 2) F)
  · have := congrArg (fun g : G => (g : Matrix (Fin 2) (Fin 2) F)) ht2
    simpa using this
  · have := congrArg (fun g : G => (g : Matrix (Fin 2) (Fin 2) F)) hyx
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, xG_coe] at this
    exact this
  · have := congrArg (fun g : G => (g : Matrix (Fin 2) (Fin 2) F)) hty
    simpa using this
  · intro h
    apply ht1
    apply Subtype.ext
    rw [h, Matrix.SpecialLinearGroup.coe_one]

end OMA.P_mo_194573

open OMA.P_mo_194573

theorem OMA.solution : type_of% @OMA.S_mo_194573.main := by
  have := G_simple
  refine ⟨G, inferInstance, G_finite, ?_, xG, ?_, no_normalized⟩
  · refine ⟨⊤, inferInstance, top_ne_bot, ?_, ?_, ?_⟩
    · intro N hN hNb
      rw [(hN.eq_bot_or_eq_top).resolve_left hNb]
    · exact (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).isSimpleGroup
    · intro h
      apply xG_uG
      exact congrArg Subtype.val (h ⟨xG, Subgroup.mem_top xG⟩ ⟨uG, Subgroup.mem_top uG⟩)
  · exact orderOf_eq_prime xG_pow xG_ne
