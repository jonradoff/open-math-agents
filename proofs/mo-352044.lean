import OMAStatements.S_mo_352044
import Mathlib

namespace OMA.S_mo_352044

open Finset

namespace CodexW56498

lemma sum_cover {n : ℕ} (s : Fin n → Finset (Gap n))
    (p : Fin n → Prop) [DecidablePred p] (f : Gap n → ℝ)
    (hc : ∀ j, ∃! i, p i ∧ j ∈ s i) :
    (∑ i, if p i then ∑ j ∈ s i, f j else 0) = ∑ j, f j := by
  classical
  calc
    _ = ∑ i, ∑ j, if p i ∧ j ∈ s i then f j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p i
      · simp [hi]
      · simp [hi]
    _ = ∑ j, ∑ i, if p i ∧ j ∈ s i then f j else 0 := Finset.sum_comm
    _ = ∑ j, f j := by
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨i, hi, hu⟩ := hc j
      rw [Finset.sum_eq_single i]
      · simp [hi.1, hi.2]
      · intro b _ hb
        have hh : ¬ (p b ∧ j ∈ s b) := by
          intro hh
          exact hb (hu b hh)
        simp [hh]
      · simp

end CodexW56498

theorem rim_eq_grid {n : ℕ} (T : Tiles ℝ n) (g : Diagram n) (x y : Gap n → ℝ)
    (h : Fits T g x y) : rim T g = 2*((∑ j, x j)+(∑ j, y j)) := by
  classical
  have hw : (∑ i, if (0 : Gap n) ∈ rows g i then tileW T g i else 0) =
      ∑ j, x j := by
    calc
      _ = ∑ i, if (0 : Gap n) ∈ rows g i then ∑ j ∈ cols g i, x j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(h.2.2 i).1]
      _ = ∑ j, x j := by
        apply CodexW56498.sum_cover
        intro j
        obtain ⟨i, hi, hu⟩ := h.1.2 j 0
        exact ⟨i, ⟨hi.2, hi.1⟩, fun k hk => hu k ⟨hk.2, hk.1⟩⟩
  have hh : (∑ i, if (0 : Gap n) ∈ cols g i then tileH T g i else 0) =
      ∑ j, y j := by
    calc
      _ = ∑ i, if (0 : Gap n) ∈ cols g i then ∑ j ∈ rows g i, y j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(h.2.2 i).2]
      _ = ∑ j, y j := by
        apply CodexW56498.sum_cover
        exact fun j => h.1.2 0 j
  unfold rim
  rw [hw, hh]
  simp only [two_nsmul]
  ring

theorem rim_card_le {n : ℕ} (T : Tiles ℚ n) (C : Finset (Diagram n))
    (hinj : Set.InjOn (rim T) C) : C.card ≤ 4^n := by
  classical
  let S : Fin n → Finset ℚ := fun i => {0, (T i).1, (T i).2, (T i).1 + (T i).2}
  let c : Diagram n → Fin n → ℚ := fun g i =>
    (if (0 : Gap n) ∈ rows g i then tileW T g i else 0) +
    (if (0 : Gap n) ∈ cols g i then tileH T g i else 0)
  let f : (Fin n → ℚ) → ℚ := fun s => 2 • ∑ i, s i
  have hc : ∀ g i, c g i ∈ S i := by
    intro g i
    cases hb : (g i).1 <;>
      by_cases hr : (0 : Gap n) ∈ rows g i <;>
      by_cases hw : (0 : Gap n) ∈ cols g i <;>
      simp [c, S, tileW, tileH, hb, hr, hw, add_comm]
  have heq : ∀ g, f (c g) = rim T g := by
    intro g
    simp [f, c, rim, Finset.sum_add_distrib, mul_add]
  have hsub : C.image (rim T) ⊆ (Fintype.piFinset S).image f := by
    intro r hr
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨c g, Fintype.mem_piFinset.mpr (hc g), heq g⟩
  calc
    C.card = (C.image (rim T)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Fintype.piFinset S).image f).card := Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset S).card := Finset.card_image_le
    _ = ∏ i, (S i).card := Fintype.card_piFinset S
    _ ≤ 4 ^ (Finset.univ : Finset (Fin n)).card :=
      Finset.prod_le_pow_card _ _ _ (fun i _ => Finset.card_le_four)
    _ = 4 ^ n := by simp

theorem program_le {n : ℕ} : program n ≤ 4^n := by
  classical
  unfold program
  apply Finset.sup_le
  intro C hC
  rw [Finset.mem_filter] at hC
  obtain ⟨T, -, -, hinj⟩ := hC.2
  exact rim_card_le T C hinj

theorem key_approx (Z : Finset ℝ) :
    ∃ Ψ : ℝ →ₗ[ℚ] ℚ, ∀ z ∈ Z, z ≠ 0 → |((Ψ z : ℚ) : ℝ) - z| < |z| := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let L : ℝ → ℝ := fun r => ∑ m ∈ (b.repr r).support, |((b.repr r m : ℚ) : ℝ)|
  have hev : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ z ∈ Z, z ≠ 0 → δ * L z < |z| := by
    rw [Filter.eventually_all_finset]
    intro z hz
    by_cases hz0 : z = 0
    · exact Filter.Eventually.of_forall (fun _ h => absurd hz0 h)
    · have ht : Filter.Tendsto (fun δ : ℝ => δ * L z) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * L z)) :=
        ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at ht
      exact (ht.eventually (gt_mem_nhds (abs_pos.2 hz0))).mono (fun δ h _ => h)
  obtain ⟨δ, hδ, hδpos⟩ := (hev.and (self_mem_nhdsWithin :
    Set.Ioi (0:ℝ) ∈ nhdsWithin (0:ℝ) (Set.Ioi 0))).exists
  have hq : ∀ m, ∃ q : ℚ, |(q : ℝ) - b m| < δ := by
    intro m
    have hd : (0:ℝ) < δ := hδpos
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show b m - δ < b m + δ by linarith)
    exact ⟨q, by rw [abs_lt]; constructor <;> linarith⟩
  choose q hq using hq
  refine ⟨b.constr ℚ q, fun z hz hz0 => ?_⟩
  have key : ∀ r : ℝ, |((b.constr ℚ q r : ℚ) : ℝ) - r| ≤ δ * L r := by
    intro r
    have h1 : ((b.constr ℚ q r : ℚ) : ℝ) =
        ∑ m ∈ (b.repr r).support, ((b.repr r m : ℚ) : ℝ) * (q m : ℝ) := by
      rw [Module.Basis.constr_apply, Finsupp.sum]
      push_cast
      simp [smul_eq_mul]
    have h2 : r = ∑ m ∈ (b.repr r).support, ((b.repr r m : ℚ) : ℝ) * b m := by
      conv_lhs => rw [← b.linearCombination_repr r]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      simp [Rat.smul_def]
    have h3 : ((b.constr ℚ q r : ℚ) : ℝ) - r =
        ∑ m ∈ (b.repr r).support, ((b.repr r m : ℚ) : ℝ) * ((q m : ℝ) - b m) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← h1, ← h2]
    rw [h3]
    calc |∑ m ∈ (b.repr r).support, ((b.repr r m : ℚ) : ℝ) * ((q m : ℝ) - b m)|
        ≤ ∑ m ∈ (b.repr r).support, |((b.repr r m : ℚ) : ℝ) * ((q m : ℝ) - b m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ (b.repr r).support, |((b.repr r m : ℚ) : ℝ)| * δ :=
          Finset.sum_le_sum (fun m _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq m).le (abs_nonneg _))
      _ = δ * L r := by
          simp only [L]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  exact lt_of_le_of_lt (key z) (hδ z hz hz0)

theorem joint_of_real {n : ℕ} (T : Tiles ℝ n) (hT : Positive T) (C : Finset (Diagram n))
    (hfit : ∀ g ∈ C, ∃ x y, Fits T g x y) (hinj : Set.InjOn (rim T) C) : joint C := by
  classical
  let X : Diagram n → Gap n → ℝ := fun g =>
    if h : ∃ x y, Fits T g x y then h.choose else fun _ => 0
  let Y : Diagram n → Gap n → ℝ := fun g =>
    if h : ∃ x y, Fits T g x y then h.choose_spec.choose else fun _ => 0
  have hXY : ∀ g ∈ C, Fits T g (X g) (Y g) := by
    intro g hg
    have h := hfit g hg
    simp only [X, Y, dif_pos h]
    exact h.choose_spec.choose_spec
  let Z : Finset ℝ := (Finset.univ.image (fun i => (T i).1)) ∪ (Finset.univ.image (fun i => (T i).2)) ∪
    (C.biUnion (fun g => Finset.univ.image (X g))) ∪ (C.biUnion (fun g => Finset.univ.image (Y g))) ∪
    ((C ×ˢ C).image (fun p => rim T p.1 - rim T p.2))
  obtain ⟨Ψ, hΨ⟩ := key_approx Z
  have hpos : ∀ z ∈ Z, 0 < z → 0 < Ψ z := by
    intro z hz hz0
    have h := hΨ z hz hz0.ne'
    rw [abs_of_pos hz0, abs_lt] at h
    exact_mod_cast (show (0:ℝ) < (Ψ z : ℝ) by linarith [h.1])
  have hne : ∀ z ∈ Z, z ≠ 0 → Ψ z ≠ 0 := by
    intro z hz hz0 h0
    have h := hΨ z hz hz0
    rw [h0] at h
    simp at h
  let T' : Tiles ℚ n := fun i => (Ψ (T i).1, Ψ (T i).2)
  have hW : ∀ g i, tileW T' g i = Ψ (tileW T g i) := by
    intro g i; unfold tileW; split_ifs <;> rfl
  have hH : ∀ g i, tileH T' g i = Ψ (tileH T g i) := by
    intro g i; unfold tileH; split_ifs <;> rfl
  have hrim : ∀ g, rim T' g = Ψ (rim T g) := by
    intro g
    unfold rim
    rw [map_nsmul, map_add, map_sum, map_sum]
    congr 2 <;> refine Finset.sum_congr rfl (fun i _ => ?_) <;> split_ifs <;> simp [hW, hH]
  have mA : ∀ i, (T i).1 ∈ Z := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  have mB : ∀ i, (T i).2 ∈ Z := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  have mX : ∀ g ∈ C, ∀ j, X g j ∈ Z := fun g hg j =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)))
  have mY : ∀ g ∈ C, ∀ j, Y g j ∈ Z := fun g hg j =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))
  have mD : ∀ g ∈ C, ∀ g' ∈ C, rim T g - rim T g' ∈ Z := fun g hg g' hg' =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨(g, g'), Finset.mem_product.2 ⟨hg, hg'⟩, rfl⟩)
  refine ⟨T', fun i => ⟨hpos _ (mA i) (hT i).1, hpos _ (mB i) (hT i).2⟩,
    fun g hg => ⟨fun j => Ψ (X g j), fun j => Ψ (Y g j), ?_⟩, ?_⟩
  · obtain ⟨hc, hxy, heq⟩ := hXY g hg
    refine ⟨hc, fun j => ⟨hpos _ (mX g hg j) (hxy j).1, hpos _ (mY g hg j) (hxy j).2⟩,
      fun i => ⟨?_, ?_⟩⟩
    · rw [hW, ← (heq i).1, map_sum]
    · rw [hH, ← (heq i).2, map_sum]
  · intro g hg g' hg' h
    rw [hrim, hrim] at h
    apply hinj hg hg'
    by_contra hne'
    have := hne _ (mD g hg g' hg') (sub_ne_zero.2 hne')
    rw [map_sub, h, sub_self] at this
    exact this rfl

theorem card_perimeters_le {n : ℕ} (T : Tiles ℝ n) (hT : Positive T) :
    (perimeters T).card ≤ program n := by
  classical
  have hs : Set.SurjOn (rim T) {g : Diagram n | ∃ x y, Fits T g x y} ↑(perimeters T) := by
    intro v hv
    unfold perimeters at hv
    rw [Finset.mem_coe, Finset.mem_image] at hv
    obtain ⟨g, hg, rfl⟩ := hv
    rw [Finset.mem_filter] at hg
    exact ⟨g, hg.2, rfl⟩
  obtain ⟨u, hu, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hj : joint u := joint_of_real T hT u (fun g hg => hu hg) hinj
  have hcard : (perimeters T).card = u.card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  rw [hcard]
  unfold program
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hj⟩)

namespace CodexW83877

theorem clear (q : ℚ) (hq : 0 ≤ q) (D : ℕ) (hD : q.den ∣ D) :
    ∃ m : ℕ, (m : ℚ) = D * q := by
  obtain ⟨k, rfl⟩ := hD
  refine ⟨k * q.num.toNat, ?_⟩
  have hn : (q.num.toNat : ℚ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  push_cast
  rw [hn]
  calc
    (k : ℚ) * q.num = k * (q.den * q) := by rw [Rat.den_mul_eq_num]
    _ = _ := by ring

theorem fit_scale {n : ℕ} (T : Tiles ℚ n) (d : ℝ) (hd : 0 < d)
    (g : Diagram n) (x y : Gap n → ℚ) (hf : Fits T g x y) :
    Fits (fun i => (d * ((T i).1 : ℝ), d * ((T i).2 : ℝ))) g
      (fun j => d * (x j : ℝ)) (fun j => d * (y j : ℝ)) := by
  refine ⟨hf.1, ?_, ?_⟩
  · intro j
    exact ⟨mul_pos hd (by exact_mod_cast (hf.2.1 j).1),
      mul_pos hd (by exact_mod_cast (hf.2.1 j).2)⟩
  · intro i
    have hx : (∑ j ∈ cols g i, (x j : ℝ)) = ((tileW T g i : ℚ) : ℝ) := by
      exact_mod_cast (hf.2.2 i).1
    have hy : (∑ j ∈ rows g i, (y j : ℝ)) = ((tileH T g i : ℚ) : ℝ) := by
      exact_mod_cast (hf.2.2 i).2
    constructor
    · rw [← Finset.mul_sum, hx]
      simp only [tileW]
      split <;> simp_all
    · rw [← Finset.mul_sum, hy]
      simp only [tileH]
      split <;> simp_all

theorem rim_scale {n : ℕ} (T : Tiles ℚ n) (d : ℝ) (g : Diagram n) :
    rim (fun i => (d * ((T i).1 : ℝ), d * ((T i).2 : ℝ))) g =
      d * ((rim T g : ℚ) : ℝ) := by
  simp [rim, tileW, tileH, mul_ite, Finset.mul_sum, mul_add, nsmul_eq_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> split_ifs <;> push_cast <;> ring

end CodexW83877

theorem exists_integer {n : ℕ} :
    ∃ I : Tiles ℕ n, Positive (integerTiles I) ∧
      program n ≤ (perimeters (integerTiles I)).card := by
  classical
  let S := (Finset.univ : Finset (Diagram n)).powerset.filter joint
  have hS : S.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    refine ⟨fun _ => (1, 1), ?_, ?_, ?_⟩
    · intro i
      norm_num
    · simp
    · intro a ha
      simp at ha
  obtain ⟨C, hC, hmax⟩ := Finset.exists_mem_eq_sup S hS Finset.card
  obtain ⟨T, hT, hfit, hinj⟩ := (Finset.mem_filter.mp hC).2
  let D : ℕ := ∏ i, (T i).1.den * (T i).2.den
  have hD : 0 < D := by
    apply Finset.prod_pos
    intro i hi
    exact Nat.mul_pos (T i).1.pos (T i).2.pos
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hden (i : Fin n) : (T i).1.den ∣ D ∧ (T i).2.den ∣ D := by
    have h : (T i).1.den * (T i).2.den ∣ D :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
  have hc (i : Fin n) : ∃ a b : ℕ,
      (a : ℚ) = D * (T i).1 ∧ (b : ℚ) = D * (T i).2 := by
    obtain ⟨a, ha⟩ := CodexW83877.clear (T i).1 (le_of_lt (hT i).1) D (hden i).1
    obtain ⟨b, hb⟩ := CodexW83877.clear (T i).2 (le_of_lt (hT i).2) D (hden i).2
    exact ⟨a, b, ha, hb⟩
  choose a b ha hb using hc
  let I : Tiles ℕ n := fun i => (a i, b i)
  have hI : integerTiles I =
      (fun i => ((D : ℝ) * ((T i).1 : ℝ), (D : ℝ) * ((T i).2 : ℝ))) := by
    funext i
    apply Prod.ext
    · change (a i : ℝ) = (D : ℝ) * ((T i).1 : ℝ)
      exact_mod_cast ha i
    · change (b i : ℝ) = (D : ℝ) * ((T i).2 : ℝ)
      exact_mod_cast hb i
  have hp : Positive (integerTiles I) := by
    rw [hI]
    intro i
    exact ⟨mul_pos hd (by exact_mod_cast (hT i).1),
      mul_pos hd (by exact_mod_cast (hT i).2)⟩
  have hr (g : Diagram n) : rim (integerTiles I) g = (D : ℝ) * ((rim T g : ℚ) : ℝ) := by
    rw [hI]
    exact CodexW83877.rim_scale T D g
  have hi : Set.InjOn (rim (integerTiles I)) C := by
    intro g hg k hk he
    apply hinj hg hk
    rw [hr, hr] at he
    have he' := mul_left_cancel₀ (ne_of_gt hd) he
    exact_mod_cast he'
  have hs : C.image (rim (integerTiles I)) ⊆ perimeters (integerTiles I) := by
    intro r hr'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr'
    apply Finset.mem_image.mpr
    refine ⟨g, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨x, y, hf⟩ := hfit g hg
    rw [hI]
    exact ⟨_, _, CodexW83877.fit_scale T D hd g x y hf⟩
  refine ⟨I, hp, ?_⟩
  calc
    program n = C.card := hmax
    _ = (C.image (rim (integerTiles I))).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ (perimeters (integerTiles I)).card := Finset.card_le_card hs

end OMA.S_mo_352044

open OMA.S_mo_352044 in
theorem OMA.solution : type_of% @OMA.S_mo_352044.main := by
  intro n hn
  refine ⟨fun T g x y h => rim_eq_grid T g x y h, ?_, program_le⟩
  obtain ⟨I, hI, hle⟩ := exists_integer (n := n)
  exact ⟨I, hI, le_antisymm (card_perimeters_le _ hI) hle,
    fun T hT => (card_perimeters_le T hT).trans hle⟩
