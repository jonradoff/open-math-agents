import OMAStatements.S_mo_251560
import Mathlib

namespace OMA.S_mo_251560
noncomputable section
open Polynomial
open scoped Classical

theorem lem_between (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min a b ≤ a + t*(b-a) ∧ a + t*(b-a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

theorem lem_prod_nonpos (o1 o2 s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (E : (1-s)*o1 + s*o2 = 0) : o1*o2 ≤ 0 := by
  have key : o1*o2 = -(s*o2^2) - (1-s)*o1^2 := by linear_combination (o1+o2) * E
  nlinarith [mul_nonneg hs0 (sq_nonneg o2), mul_nonneg (sub_nonneg.2 hs1) (sq_nonneg o1)]

theorem lem_closed_to_test (a b c d : Point) (h : closedMeet a b c d) : testMeet a b c d := by
  obtain ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩ := h
  have bx1 := lem_between a.1 b.1 t ht0 ht1
  have bx2 := lem_between c.1 d.1 s hs0 hs1
  have by1 := lem_between a.2 b.2 t ht0 ht1
  have by2 := lem_between c.2 d.2 s hs0 hs1
  rw [← hx] at bx2
  rw [← hy] at by2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (max_le bx1.1 bx2.1) (le_min bx1.2 bx2.2)
  · exact le_trans (max_le by1.1 by2.1) (le_min by1.2 by2.2)
  · exact lem_prod_nonpos _ _ s hs0 hs1
      (by unfold orient; linear_combination (b.2-a.2) * hx - (b.1-a.1) * hy)
  · exact lem_prod_nonpos _ _ t ht0 ht1
      (by unfold orient; linear_combination (d.1-c.1) * hy - (d.2-c.2) * hx)

theorem lem_unit (y D : ℝ) (hD : D ≠ 0) (h : y*(y-D) ≤ 0) : 0 ≤ y/D ∧ y/D ≤ 1 := by
  have hD2 : 0 < D^2 := by positivity
  have e : y/D = (y*D)/D^2 := by field_simp
  rw [e]
  constructor
  · apply div_nonneg _ hD2.le; nlinarith
  · rw [div_le_one hD2]; nlinarith [sq_nonneg (y-D)]

theorem lem_ttc_np (a b c d : Point) (hD : (b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1) ≠ 0)
    (h2 : orient a b c*orient a b d ≤ 0) (h3 : orient c d a*orient c d b ≤ 0) :
    closedMeet a b c d := by
  obtain ⟨D, hDdef⟩ : ∃ D, (b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1) = D := ⟨_, rfl⟩
  rw [hDdef] at hD
  have e2 : orient a b d = orient a b c + D := by rw [← hDdef]; unfold orient; ring
  have e3 : orient c d b = orient c d a - D := by rw [← hDdef]; unfold orient; ring
  rw [e2] at h2
  rw [e3] at h3
  have ht := lem_unit (orient c d a) D hD h3
  have hs := lem_unit (-(orient a b c)) D hD (by nlinarith)
  refine ⟨orient c d a / D, -(orient a b c) / D, ht.1, ht.2, hs.1, hs.2, ?_, ?_⟩
  · have k : a.1 * D + orient c d a * (b.1 - a.1) = c.1 * D + -(orient a b c) * (d.1 - c.1) := by
      rw [← hDdef]; unfold orient; ring
    field_simp
    linear_combination k
  · have k : a.2 * D + orient c d a * (b.2 - a.2) = c.2 * D + -(orient a b c) * (d.2 - c.2) := by
      rw [← hDdef]; unfold orient; ring
    field_simp
    linear_combination k

theorem lem_par_point (a b c d : Point) (hab : a = b) (h : testMeet a b c d) :
    closedMeet a b c d := by
  subst b
  have hc : orient c d a = 0 := by
    have hh := h.2.2
    nlinarith [sq_nonneg (orient c d a)]
  have hx : min c.1 d.1 ≤ a.1 ∧ a.1 ≤ max c.1 d.1 := by
    have hh := h.1.1
    simp only [intervalOverlap, min_self, max_self, max_le_iff, le_min_iff] at hh
    exact ⟨hh.1.2, hh.2.1⟩
  have hy : min c.2 d.2 ≤ a.2 ∧ a.2 ≤ max c.2 d.2 := by
    have hh := h.1.2
    simp only [intervalOverlap, min_self, max_self, max_le_iff, le_min_iff] at hh
    exact ⟨hh.1.2, hh.2.1⟩
  have hb : ∀ x u v : ℝ, min u v ≤ x → x ≤ max u v →
      (x-u)*((x-u)-(v-u)) ≤ 0 := by
    intro x u v hlo hhi
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv] at hlo
      rw [max_eq_right huv] at hhi
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    · rw [min_eq_right hvu] at hlo
      rw [max_eq_left hvu] at hhi
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  unfold orient at hc
  by_cases hd : d.1 - c.1 ≠ 0
  · have hs := lem_unit (a.1-c.1) (d.1-c.1) hd (hb _ _ _ hx.1 hx.2)
    refine ⟨0, (a.1-c.1)/(d.1-c.1), le_rfl, zero_le_one, hs.1, hs.2, ?_, ?_⟩
    · simp only [zero_mul, add_zero]
      field_simp
      <;> ring
    · simp only [zero_mul, add_zero]
      field_simp
      <;> nlinarith [hc]
  · have hd0 : d.1 = c.1 := by simpa only [ne_eq, not_not, sub_eq_zero] using hd
    have hx0 : a.1 = c.1 := by simpa only [hd0, min_self, max_self, le_antisymm_iff, and_comm] using hx
    by_cases he : d.2 - c.2 ≠ 0
    · have hs := lem_unit (a.2-c.2) (d.2-c.2) he (hb _ _ _ hy.1 hy.2)
      refine ⟨0, (a.2-c.2)/(d.2-c.2), le_rfl, zero_le_one, hs.1, hs.2, ?_, ?_⟩
      · simp [hd0, hx0]
      · simp only [zero_mul, add_zero]
        field_simp
        <;> ring
    · have he0 : d.2 = c.2 := by simpa only [ne_eq, not_not, sub_eq_zero] using he
      have hy0 : a.2 = c.2 := by simpa only [he0, min_self, max_self, le_antisymm_iff, and_comm] using hy
      refine ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, ?_, ?_⟩
      · simpa only [zero_mul, add_zero] using hx0
      · simpa only [zero_mul, add_zero] using hy0

namespace CodexW78594

theorem interval_param (a b x : ℝ) (hlo : min a b ≤ x) (hhi : x ≤ max a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a + t * (b - a) = x := by
  by_cases h : b - a = 0
  · have hab : b = a := sub_eq_zero.mp h
    subst b
    simp only [min_self, max_self] at hlo hhi
    exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hp : (x - a) * ((x - a) - (b - a)) ≤ 0 := by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab] at hlo
        rw [max_eq_right hab] at hhi
        nlinarith
      · rw [min_eq_right hab] at hlo
        rw [max_eq_left hab] at hhi
        nlinarith
    obtain ⟨ht0, ht1⟩ := lem_unit (x - a) (b - a) h hp
    refine ⟨(x - a) / (b - a), ht0, ht1, ?_⟩
    rw [div_mul_cancel₀ _ h]
    ring

end CodexW78594

theorem lem_par_line (a b c d : Point) (hu : b.1 - a.1 ≠ 0)
    (hD : (b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1) = 0)
    (hc : orient a b c = 0) (hbox : intervalOverlap a.1 b.1 c.1 d.1) :
    closedMeet a b c d := by
  let x := max (min a.1 b.1) (min c.1 d.1)
  have ha0 : min a.1 b.1 ≤ x := le_max_left _ _
  have hc0 : min c.1 d.1 ≤ x := le_max_right _ _
  have ha1 : x ≤ max a.1 b.1 := le_trans hbox (min_le_left _ _)
  have hc1 : x ≤ max c.1 d.1 := le_trans hbox (min_le_right _ _)
  obtain ⟨t, ht0, ht1, ht⟩ := CodexW78594.interval_param a.1 b.1 x ha0 ha1
  obtain ⟨s, hs0, hs1, hs⟩ := CodexW78594.interval_param c.1 d.1 x hc0 hc1
  have hx : a.1 + t * (b.1 - a.1) = c.1 + s * (d.1 - c.1) := ht.trans hs.symm
  refine ⟨t, s, ht0, ht1, hs0, hs1, hx, ?_⟩
  apply mul_left_cancel₀ hu
  unfold orient at hc
  linear_combination (b.2 - a.2) * hx - hc - s * hD

theorem lem_ttc_par (a b c d : Point) (hD : (b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1) = 0)
    (h : testMeet a b c d) : closedMeet a b c d := by
  by_cases hab : a = b
  · exact lem_par_point a b c d hab h
  have e2 : orient a b d = orient a b c + ((b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1)) := by
    unfold orient; ring
  have h2 := h.2.1
  rw [e2, hD, add_zero] at h2
  have hc : orient a b c = 0 := by nlinarith [sq_nonneg (orient a b c)]
  by_cases hu : b.1 - a.1 ≠ 0
  · exact lem_par_line a b c d hu hD hc h.1.1
  · push_neg at hu
    have hu2 : b.2 - a.2 ≠ 0 := by
      intro h0; apply hab; ext <;> linarith
    have key := lem_par_line (a.2, a.1) (b.2, b.1) (c.2, c.1) (d.2, d.1) hu2
      (by simp only; linear_combination -hD) (by unfold orient at hc ⊢; simp only; linear_combination -hc) h.1.2
    obtain ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩ := key
    exact ⟨t, s, ht0, ht1, hs0, hs1, hy, hx⟩

theorem lem_test_to_closed (a b c d : Point) (h : testMeet a b c d) : closedMeet a b c d := by
  by_cases hD : (b.1-a.1)*(d.2-c.2) - (b.2-a.2)*(d.1-c.1) = 0
  · exact lem_ttc_par a b c d hD h
  · exact lem_ttc_np a b c d hD h.2.1 h.2.2

theorem lem_meet_iff (a b c d : Point) : closedMeet a b c d ↔ testMeet a b c d :=
  ⟨lem_closed_to_test a b c d, lem_test_to_closed a b c d⟩

theorem lem_card_fit {n : ℕ} (U : Mask n) (p0 : Equiv.Perm (Fin n))
    (h0 : ∀ m ∈ U, fitsMark p0 m) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ m ∈ U, fitsMark p m)).card =
      (n - (domain U).card).factorial := by
  classical
  have hfit (p : Equiv.Perm (Fin n)) :
      (∀ m ∈ U, fitsMark p m) ↔ ∀ x ∈ domain U, p x = p0 x := by
    constructor
    · intro hp x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        exact (hp m hm).1.trans (h0 m hm).1.symm
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        exact (hp m hm).2.trans (h0 m hm).2.symm
    · intro hp m hm
      constructor
      · exact (hp m.1.1 (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨m, hm, rfl⟩))).trans (h0 m hm).1
      · exact (hp m.1.2 (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨m, hm, rfl⟩))).trans (h0 m hm).2
  have hmem (q : Equiv.Perm (Fin n)) :
      q ∈ permsOfFinset (domain U)ᶜ ↔ ∀ x ∈ domain U, q x = x := by
    rw [mem_perms_of_finset_iff]
    constructor
    · intro h x hx
      by_contra hn
      exact (Finset.mem_compl.mp (h hn)) hx
    · intro h x hx
      exact Finset.mem_compl.mpr (fun hd => hx (h x hd))
  calc
    _ = (permsOfFinset (domain U)ᶜ).card := by
      apply Finset.card_bij (fun p _ => p0⁻¹ * p)
      · intro p hp
        apply (hmem _).2
        intro x hx
        have he := (hfit p).1 (Finset.mem_filter.mp hp).2 x hx
        simp [Equiv.Perm.mul_apply, he]
      · intro p hp q hq he
        exact mul_left_cancel he
      · intro q hq
        refine ⟨p0 * q, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, (hfit _).2 ?_⟩
          intro x hx
          simp [Equiv.Perm.mul_apply, (hmem q).1 hq x hx]
        · simp
    _ = (n - (domain U).card).factorial := by
      rw [card_perms_of_finset, Finset.card_compl]
      simp

theorem lem_weight_eq {n : ℕ} (U : Mask n) :
    weight U = (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ m ∈ U, fitsMark p m)).card := by
  unfold weight
  split_ifs with h
  · obtain ⟨p0, hp0⟩ := h
    exact (lem_card_fit U p0 hp0).symm
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    exact h ⟨p, hp⟩

theorem lem_gp_eq {n : ℕ} (A B : Fin n → Point) (p : Equiv.Perm (Fin n)) :
    (geomMask A B).filter (fun m => fitsMark p m) =
      (crosses A B p).image (fun ij => (ij, (p ij.1, p ij.2))) := by
  have hg : ∀ m : Mark n, m ∈ geomMask A B ↔
      valid m ∧ testMeet (A m.1.1) (B m.2.1) (A m.1.2) (B m.2.2) := by
    intro m; unfold geomMask; simp
  have hc : ∀ ij : Pair n, ij ∈ crosses A B p ↔
      ij.1 < ij.2 ∧ closedMeet (A ij.1) (B (p ij.1)) (A ij.2) (B (p ij.2)) := by
    intro ij; unfold crosses; simp
  ext ⟨⟨i, j⟩, ⟨k, l⟩⟩
  rw [Finset.mem_filter, hg, Finset.mem_image]
  simp only [hc, fitsMark, valid, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨⟨⟨hij, hkl⟩, hT⟩, hk, hl⟩
    subst hk; subst hl
    exact ⟨i, j, ⟨hij, (lem_meet_iff _ _ _ _).2 hT⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨i', j', ⟨hij, hC⟩, ⟨h1, h2⟩, h3, h4⟩
    subst h1; subst h2; subst h3; subst h4
    refine ⟨⟨⟨hij, ?_⟩, (lem_meet_iff _ _ _ _).1 hC⟩, rfl, rfl⟩
    exact fun h => (ne_of_lt hij) (p.injective h)

theorem part1 (n : ℕ) (A B : Fin n → Point) (R : Type) [CommRing R] (z : Pair n → R) :
    ∑ p : Equiv.Perm (Fin n), ∏ ij ∈ crosses A B p, z ij =
      ∑ U ∈ (geomMask A B).powerset, (weight U : R) * ∏ m ∈ U, (z m.1-1) := by
  have step1 : ∀ p : Equiv.Perm (Fin n), ∏ ij ∈ crosses A B p, z ij =
      ∑ U ∈ (geomMask A B).powerset,
        if (∀ m ∈ U, fitsMark p m) then ∏ m ∈ U, (z m.1 - 1) else 0 := by
    intro p
    have e1 : ∏ ij ∈ crosses A B p, z ij =
        ∏ m ∈ (geomMask A B).filter (fun m => fitsMark p m), ((z m.1 - 1) + 1) := by
      rw [lem_gp_eq, Finset.prod_image]
      · simp
      · intro x _ y _ h
        exact (Prod.ext_iff.mp h).1
    rw [e1, Finset.prod_add_one, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext U
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff]
    constructor
    · intro h; exact ⟨fun m hm => (h hm).1, fun m hm => (h hm).2⟩
    · rintro ⟨h1, h2⟩ m hm; exact ⟨h1 hm, h2 m hm⟩
  simp_rw [step1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  rw [← Finset.sum_filter, Finset.sum_const, lem_weight_eq, nsmul_eq_mul]

theorem lem_cross_poly {n : ℕ} (A B : Fin n → Point) :
    crossingPolynomial A B = (profile (geomMask A B)).comp (X - 1) := by
  have h := part1 n A B (Polynomial ℤ) (fun _ => X)
  simp only [Finset.prod_const] at h
  unfold crossingPolynomial profile
  rw [h, Polynomial.sum_comp]
  apply Finset.sum_congr rfl
  intro U _
  simp [Polynomial.mul_comp, Polynomial.X_pow_comp]

theorem lem_comp_inj : Function.Injective (fun g : Polynomial ℤ => g.comp (X - 1)) := by
  intro f g h
  have := congrArg (fun q => q.comp (X + 1)) h
  simpa [Polynomial.comp_assoc] using this

theorem part2 (n : ℕ) : attainable n = ↑((profiles n).image (fun g => g.comp (X-1))) ∧
    Nat.card (attainable n) = (profiles n).card := by
  have hset : attainable n = ↑((profiles n).image (fun g => g.comp (X-1))) := by
    ext f
    simp only [attainable, profiles, Set.mem_setOf_eq, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨A, B, hd, rfl⟩
      refine ⟨profile (geomMask A B), ⟨geomMask A B, ⟨A, B, hd, fun m => ?_⟩, rfl⟩,
        (lem_cross_poly A B).symm⟩
      simp [geomMask]
    · rintro ⟨g, ⟨T, ⟨A, B, hd, hT⟩, rfl⟩, rfl⟩
      have hT' : geomMask A B = T := by
        ext m; rw [hT m]; simp [geomMask]
      exact ⟨A, B, hd, by rw [lem_cross_poly, hT']⟩
  refine ⟨hset, ?_⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ lem_comp_inj]

theorem lem_crosses_two (A B : Fin 2 → Point) (p : Equiv.Perm (Fin 2)) :
    (crosses A B p).card = if closedMeet (A 0) (B (p 0)) (A 1) (B (p 1)) then 1 else 0 := by
  classical
  by_cases h : closedMeet (A 0) (B (p 0)) (A 1) (B (p 1))
  · have he : crosses A B p = {(0, 1)} := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [crosses, h]
    simp [he, h]
  · have he : crosses A B p = ∅ := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [crosses, h]
    simp [he, h]

namespace CodexW89976

theorem formula (A B : Fin 2 → Point) :
    crossingPolynomial A B =
      X ^ (if closedMeet (A 0) (B 0) (A 1) (B 1) then 1 else 0) +
      X ^ (if closedMeet (A 0) (B 1) (A 1) (B 0) then 1 else 0) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap 0 1} := by decide
  rw [crossingPolynomial, hu, Finset.sum_pair (by decide)]
  by_cases h0 : closedMeet (A 0) (B 0) (A 1) (B 1) <;>
    by_cases h1 : closedMeet (A 0) (B 1) (A 1) (B 0) <;>
    simp [lem_crosses_two, h0, h1]

end CodexW89976

theorem part3 : attainable 2 = {(2 : Polynomial ℤ), 1+X, 2*X} := by
  ext f
  constructor
  · rintro ⟨A, B, hd, rfl⟩
    rw [CodexW89976.formula]
    split_ifs <;> norm_num [Set.mem_insert_iff, Set.mem_singleton_iff, two_mul, add_comm]
  · intro hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨![(0, 0), (1, 1)], ![(1, 0), (0, 1)], ?_, ?_⟩
      · intro x y
        rcases x with x | x <;> rcases y with y | y <;>
          fin_cases x <;> fin_cases y <;> norm_num [Sum.elim, Prod.mk.injEq]
      · have h0 : ¬ closedMeet (0, 0) (1, 0) (1, 1) (0, 1) := by
          rintro ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
          norm_num at hy
        have h1 : ¬ closedMeet (0, 0) (0, 1) (1, 1) (1, 0) := by
          rintro ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
          norm_num at hx
        norm_num [CodexW89976.formula, h0, h1]
    · refine ⟨![(0, 0), (1, 0)], ![(0, 1), (1, 1)], ?_, ?_⟩
      · intro x y
        rcases x with x | x <;> rcases y with y | y <;>
          fin_cases x <;> fin_cases y <;> norm_num [Sum.elim, Prod.mk.injEq]
      · have h0 : ¬ closedMeet (0, 0) (0, 1) (1, 0) (1, 1) := by
          rintro ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
          norm_num at hx
        have h1 : closedMeet (0, 0) (1, 1) (1, 0) (0, 1) := by
          refine ⟨1/2, 1/2, ?_⟩
          norm_num
        norm_num [CodexW89976.formula, h0, h1]
    · refine ⟨![(0, 0), (1, 0)], ![(2, 0), (3, 0)], ?_, ?_⟩
      · intro x y
        rcases x with x | x <;> rcases y with y | y <;>
          fin_cases x <;> fin_cases y <;> norm_num [Sum.elim, Prod.mk.injEq]
      · have h0 : closedMeet (0, 0) (2, 0) (1, 0) (3, 0) := by
          refine ⟨1/2, 0, ?_⟩
          norm_num
        have h1 : closedMeet (0, 0) (3, 0) (1, 0) (2, 0) := by
          refine ⟨1/3, 0, ?_⟩
          norm_num
        simp [CodexW89976.formula, h0, h1, two_mul]

end
end OMA.S_mo_251560

theorem OMA.solution : type_of% @OMA.S_mo_251560.main := by
  exact ⟨fun n A B R _ z => OMA.S_mo_251560.part1 n A B R z,
    fun n => OMA.S_mo_251560.part2 n, OMA.S_mo_251560.part3⟩
