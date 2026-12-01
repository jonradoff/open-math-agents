import OMAStatements.S_mo_424553

/-!
# mo-424553: TV nets of the simplex at level 1 - (log n)^(-α) are superpolynomial

Put `δ = (log n)^(-α) = 1/t`, `h = d + 1`, `s = ceil(2 h t)`, `M = ceil(2 s t)`.

* `tv p q = 1 - overlap p q`, so covering `p` within `1 - δ` means overlap at least `δ`.
* For `S` with `s` elements let `p_S` be uniform on `S`. If `q` covers `p_S`, then `S` meets the
  heavy set `H_q = {i : q i >= δ/(2s)}` in at least `δ s / 2 >= h` points (`covered_inter`),
  and `H_q` has at most `2 s / δ <= M` points (`heavy_card`).
* One `q` therefore covers at most `M^h C(n, s-h)` of the `s`-sets (`count_covered`), so
  `C(n,s) <= |C| M^h C(n,s-h)`; with `C(n,s-h) (n-s+1)^h <= C(n,s) s^h` (`choose_ratio`) this
  gives `(n-s+1)^h <= |C| (M s)^h` (`core`).
* `M s` is polylogarithmic in `n`, so for large `n` we get `n^d (M s)^h <= (n-s+1)^h`
  (`eventually_big`, `final_ineq`), hence `n^d <= |C|`.
-/

namespace Sol424553

open Finset OMA.S_mo_424553 Filter Asymptotics

/-! ## Shared definitions -/

/-- The uniform distribution on `S`, as a plain function. -/
noncomputable def unifFun {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ S then 1 / (S.card : ℝ) else 0

/-- The heavy coordinates of `q` at level `δ/(2s)`. -/
noncomputable def heavy {n : ℕ} (s : ℕ) (δ : ℝ) (q : Dist n) : Finset (Fin n) :=
  univ.filter fun i => δ / (2 * s) ≤ (q : Fin n → ℝ) i

/-! ## W1: distributions -/

namespace W1

lemma abs_eq_min (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring

lemma sum_one {n : ℕ} (p : Dist n) : ∑ i, (p : Fin n → ℝ) i = 1 := p.2.2

end W1

lemma tv_eq (n : ℕ) (p q : Dist n) : tv n p q = 1 - overlap n p q := by
  unfold tv overlap
  simp_rw [W1.abs_eq_min]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, W1.sum_one p,
    W1.sum_one q]
  ring

lemma unifFun_mem {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    unifFun S ∈ stdSimplex ℝ (Fin n) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  refine ⟨fun i => ?_, ?_⟩
  · unfold unifFun
    split_ifs <;> positivity
  · unfold unifFun
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp

lemma covered_inter (n s h : ℕ) (δ : ℝ) (hδ : 0 < δ) (hs : 1 ≤ s)
    (hh : (h : ℝ) ≤ δ * s / 2) (S : Finset (Fin n)) (hS : S.card = s) (p q : Dist n)
    (hp : (p : Fin n → ℝ) = unifFun S) (hcov : tv n p q ≤ 1 - δ) :
    h ≤ (S ∩ heavy s δ q).card := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hov : δ ≤ overlap n p q := by rw [tv_eq] at hcov; linarith
  set H := heavy s δ q with hHdef
  have hmemH : ∀ i, i ∈ H ↔ δ / (2 * s) ≤ (q : Fin n → ℝ) i := by
    intro i
    simp [hHdef, heavy]
  have hpt : ∀ i, min ((p : Fin n → ℝ) i) ((q : Fin n → ℝ) i) ≤
      (if i ∈ S ∩ H then 1 / (s : ℝ) else 0) + (if i ∈ S then δ / (2 * s) else 0) := by
    intro i
    have hq := q.2.1 i
    have hd : 0 ≤ δ / (2 * s) := by positivity
    rw [hp]
    by_cases hiS : i ∈ S
    · have hu : unifFun S i = 1 / (s : ℝ) := by simp [unifFun, hiS, hS]
      rw [hu, if_pos hiS]
      by_cases hiH : i ∈ H
      · rw [if_pos (Finset.mem_inter.2 ⟨hiS, hiH⟩)]
        have := min_le_left (1 / (s : ℝ)) ((q : Fin n → ℝ) i)
        linarith
      · rw [if_neg (fun h' => hiH (Finset.mem_inter.1 h').2)]
        have h1 : (q : Fin n → ℝ) i < δ / (2 * s) := by
          by_contra hc
          push Not at hc
          exact hiH ((hmemH i).2 hc)
        have := min_le_right (1 / (s : ℝ)) ((q : Fin n → ℝ) i)
        linarith
    · have hu : unifFun S i = 0 := by simp [unifFun, hiS]
      rw [hu, if_neg hiS, if_neg (fun h' => hiS (Finset.mem_inter.1 h').1)]
      have := min_le_left (0 : ℝ) ((q : Fin n → ℝ) i)
      linarith
  have hsum : overlap n p q ≤ ((S ∩ H).card : ℝ) * (1 / s) + (s : ℝ) * (δ / (2 * s)) := by
    unfold overlap
    calc ∑ i, min ((p : Fin n → ℝ) i) ((q : Fin n → ℝ) i)
        ≤ ∑ i, ((if i ∈ S ∩ H then 1 / (s : ℝ) else 0) + (if i ∈ S then δ / (2 * s) else 0)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hS]
  have key : (s : ℝ) * (δ / (2 * s)) = δ / 2 := by field_simp
  rw [key] at hsum
  have h2 : δ / 2 ≤ ((S ∩ H).card : ℝ) * (1 / s) := by linarith
  have h3 : δ / 2 * s ≤ ((S ∩ H).card : ℝ) := by
    calc δ / 2 * s ≤ ((S ∩ H).card : ℝ) * (1 / s) * s :=
          mul_le_mul_of_nonneg_right h2 hs0.le
      _ = ((S ∩ H).card : ℝ) := by field_simp
  have hc : (h : ℝ) ≤ ((S ∩ H).card : ℝ) := by linarith
  exact_mod_cast hc

lemma heavy_card (n s M : ℕ) (δ : ℝ) (hδ : 0 < δ) (hs : 1 ≤ s)
    (hM : 2 * (s : ℝ) / δ ≤ M) (q : Dist n) : (heavy s δ q).card ≤ M := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : ((heavy s δ q).card : ℝ) * (δ / (2 * s)) ≤
      ∑ i ∈ heavy s δ q, (q : Fin n → ℝ) i := by
    have := Finset.card_nsmul_le_sum (heavy s δ q) (fun i => (q : Fin n → ℝ) i) (δ / (2 * s))
      (fun i hi => by simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi)
    rwa [nsmul_eq_mul] at this
  have h2 : ∑ i ∈ heavy s δ q, (q : Fin n → ℝ) i ≤ ∑ i, (q : Fin n → ℝ) i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => q.2.1 i)
  rw [W1.sum_one q] at h2
  have h4 := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity : (0 : ℝ) ≤ 2 * s)
  have h5 : ((heavy s δ q).card : ℝ) * (δ / (2 * s)) * (2 * s) =
      ((heavy s δ q).card : ℝ) * δ := by field_simp
  have h3 : ((heavy s δ q).card : ℝ) ≤ 2 * s / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  exact_mod_cast h3.trans hM

/-! ## W2: counting -/

namespace W2

lemma supersets_card (n s : ℕ) (T : Finset (Fin n)) :
    ((powersetCard s (univ : Finset (Fin n))).filter fun S => T ⊆ S).card
      ≤ n.choose (s - T.card) := by
  have h1 : (powersetCard (s - T.card) (univ : Finset (Fin n))).card = n.choose (s - T.card) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← h1]
  apply Finset.card_le_card_of_injOn (fun S => S \ T)
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_sdiff_of_subset hS.2, hS.1.2]
  · intro S1 hS1 S2 hS2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at hS1 hS2
    have e1 := sdiff_union_of_subset hS1.2
    have e2 := sdiff_union_of_subset hS2.2
    simp only at heq
    rw [← e1, ← e2, heq]

lemma step (n s j : ℕ) (hj : j + 1 ≤ s) (hsn : s ≤ n) :
    n.choose j * (n - s + 1) ≤ n.choose (j + 1) * s := by
  calc n.choose j * (n - s + 1) ≤ n.choose j * (n - j) := Nat.mul_le_mul_left _ (by omega)
    _ = n.choose (j + 1) * (j + 1) := (Nat.choose_succ_right_eq n j).symm
    _ ≤ n.choose (j + 1) * s := Nat.mul_le_mul_left _ hj

lemma ratio_aux (n s : ℕ) (hsn : s ≤ n) : ∀ t, t ≤ s →
    n.choose (s - t) * (n - s + 1) ^ t ≤ n.choose s * s ^ t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have hst : s - t = (s - (t + 1)) + 1 := by omega
    have key := step n s (s - (t + 1)) (by omega) hsn
    rw [← hst] at key
    calc n.choose (s - (t + 1)) * (n - s + 1) ^ (t + 1)
        = (n.choose (s - (t + 1)) * (n - s + 1)) * (n - s + 1) ^ t := by
          rw [pow_succ]; ring
      _ ≤ (n.choose (s - t) * s) * (n - s + 1) ^ t := Nat.mul_le_mul_right _ key
      _ = (n.choose (s - t) * (n - s + 1) ^ t) * s := by ring
      _ ≤ (n.choose s * s ^ t) * s := Nat.mul_le_mul_right _ ih'
      _ = n.choose s * s ^ (t + 1) := by rw [pow_succ]; ring

end W2

lemma count_covered (n s h M : ℕ) (H : Finset (Fin n)) (hH : H.card ≤ M) :
    ((powersetCard s (univ : Finset (Fin n))).filter fun S => h ≤ (S ∩ H).card).card
      ≤ M ^ h * n.choose (s - h) := by
  have hsub : ((powersetCard s (univ : Finset (Fin n))).filter fun S => h ≤ (S ∩ H).card) ⊆
      (powersetCard h H).biUnion
        (fun T => (powersetCard s (univ : Finset (Fin n))).filter (fun S => T ⊆ S)) := by
    intro S hS
    rw [mem_filter] at hS
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hS.2
    rw [mem_biUnion]
    refine ⟨T, ?_, ?_⟩
    · rw [mem_powersetCard]; exact ⟨hT.trans inter_subset_right, hTc⟩
    · rw [mem_filter]; exact ⟨hS.1, hT.trans inter_subset_left⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ T ∈ powersetCard h H,
          ((powersetCard s (univ : Finset (Fin n))).filter (fun S => T ⊆ S)).card :=
        card_biUnion_le
    _ ≤ ∑ T ∈ powersetCard h H, n.choose (s - h) := by
        apply sum_le_sum
        intro T hT
        rw [mem_powersetCard] at hT
        have := W2.supersets_card n s T
        rw [hT.2] at this
        exact this
    _ = (powersetCard h H).card * n.choose (s - h) := by rw [sum_const, smul_eq_mul]
    _ ≤ M ^ h * n.choose (s - h) := by
        apply Nat.mul_le_mul_right
        rw [card_powersetCard]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hH _)

lemma choose_ratio (n s h : ℕ) (hhs : h ≤ s) (hsn : s ≤ n) :
    n.choose (s - h) * (n - s + 1) ^ h ≤ n.choose s * s ^ h := by
  exact W2.ratio_aux n s hsn h hhs

/-! ## W3: asymptotics -/

lemma eventually_big (α : ℝ) (hα : 0 < α) (K : ℝ) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 3 ≤ n ∧ K * (Real.log n ^ α) ^ k ≤ n := by
  have _hα0 : 0 ≤ α := hα.le
  have hlo := isLittleO_log_rpow_rpow_atTop (α * k) (zero_lt_one' ℝ)
  have hc : (0:ℝ) < 1 / (|K| + 1) := by positivity
  have hb := hlo.bound hc
  have hev : ∀ᶠ x : ℝ in atTop, K * (Real.log x ^ α) ^ k ≤ x := by
    filter_upwards [hb, eventually_ge_atTop (1:ℝ)] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hx0 : (0:ℝ) ≤ x := by linarith
    rw [← Real.rpow_mul_natCast hl]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _), Real.rpow_one,
      Real.norm_of_nonneg hx0] at hx
    have hL : 0 ≤ Real.log x ^ (α * k) := Real.rpow_nonneg hl _
    have hK1 : 0 < |K| + 1 := by positivity
    calc K * Real.log x ^ (α * k) ≤ |K| * Real.log x ^ (α * k) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) hL
      _ ≤ (|K| + 1) * Real.log x ^ (α * k) := by nlinarith
      _ ≤ (|K| + 1) * (1 / (|K| + 1) * x) := mul_le_mul_of_nonneg_left hx hK1.le
      _ = x := by field_simp
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hn.and (eventually_ge_atTop 3))
  exact ⟨N, fun n hn => ⟨(hN n hn).2, (hN n hn).1⟩⟩

lemma final_ineq (n d s M : ℕ) (t : ℝ) (ht : 1 ≤ t)
    (hs : (s : ℝ) < 2 * ((d : ℝ) + 1) * t + 1) (hM : (M : ℝ) < 2 * s * t + 1)
    (hK : (54 * ((d : ℝ) + 1) ^ 2 * t ^ 3) ^ (d + 1) ≤ n) :
    s ≤ n ∧ n ^ d * (M * s) ^ (d + 1) ≤ (n - s + 1) ^ (d + 1) := by
  obtain ⟨h, hhd⟩ : ∃ h : ℝ, h = (d : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 54 * h ^ 2 * t ^ 3 := ⟨_, rfl⟩
  rw [← hhd] at hs hK
  rw [← hB] at hK
  have hh1 : 1 ≤ h := by rw [hhd]; have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hht : 1 ≤ h * t := by nlinarith
  have hs3 : (s:ℝ) ≤ 3 * h * t := by nlinarith
  have hsq : (s:ℝ) ^ 2 ≤ (3 * h * t) ^ 2 := pow_le_pow_left₀ s0 hs3 2
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have h3t : 1 ≤ 3 * h * t ^ 2 := by nlinarith
  have h3 : 3 * h * t ≤ 9 * h ^ 2 * t ^ 3 := by
    have := mul_le_mul_of_nonneg_left h3t (by positivity : (0:ℝ) ≤ 3 * h * t)
    nlinarith
  have hMs : (M:ℝ) * s ≤ B / 2 := by
    calc (M:ℝ) * s ≤ (2 * s * t + 1) * s := mul_le_mul_of_nonneg_right hM.le s0
      _ = 2 * t * (s:ℝ) ^ 2 + s := by ring
      _ ≤ 2 * t * (3 * h * t) ^ 2 + 3 * h * t := by
          have : (0:ℝ) ≤ 2 * t := by linarith
          have := mul_le_mul_of_nonneg_left hsq this
          linarith
      _ ≤ B / 2 := by rw [hB]; nlinarith
  have hB1 : 1 ≤ B := by
    rw [hB]
    have : 1 ≤ h ^ 2 := one_le_pow₀ hh1
    have : 1 ≤ t ^ 3 := one_le_pow₀ ht
    nlinarith
  have hBn : B ≤ n := le_trans (le_self_pow₀ hB1 (Nat.succ_ne_zero d)) hK
  have hsB : (s:ℝ) ≤ B / 2 := by rw [hB]; nlinarith
  have hsn' : (s:ℝ) ≤ n := by linarith
  have hsn : s ≤ n := by exact_mod_cast hsn'
  refine ⟨hsn, ?_⟩
  have key : (n:ℝ) ^ d * ((M:ℝ) * s) ^ (d + 1) ≤ ((n:ℝ) - s + 1) ^ (d + 1) := by
    calc (n:ℝ) ^ d * ((M:ℝ) * s) ^ (d + 1) ≤ (n:ℝ) ^ d * (B / 2) ^ (d + 1) := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMs _)
          positivity
      _ = (n:ℝ) ^ d * B ^ (d + 1) / 2 ^ (d + 1) := by rw [div_pow]; ring
      _ ≤ (n:ℝ) ^ d * n / 2 ^ (d + 1) := by gcongr
      _ = ((n:ℝ) / 2) ^ (d + 1) := by rw [div_pow, pow_succ (n:ℝ) d]
      _ ≤ ((n:ℝ) - s + 1) ^ (d + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : ((n ^ d * (M * s) ^ (d + 1) : ℕ) : ℝ) ≤ (((n - s + 1) ^ (d + 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hsn]
    exact key
  exact_mod_cast h2

/-! ## Lead: assembly -/

lemma core (n s h M : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 1 ≤ s) (hsn : s ≤ n)
    (hh : (h : ℝ) ≤ δ * s / 2) (hM : 2 * (s : ℝ) / δ ≤ M) (C : Finset (Dist n))
    (hC : Cover n (1 - δ) C) : (n - s + 1) ^ h ≤ C.card * (M * s) ^ h := by
  classical
  have hhs : h ≤ s := by
    have h1 : δ * s / 2 ≤ s := by
      have : (0:ℝ) ≤ s := Nat.cast_nonneg s
      nlinarith
    have : (h:ℝ) ≤ s := le_trans hh h1
    exact_mod_cast this
  set Fam := powersetCard s (univ : Finset (Fin n)) with hFam
  have hsub : Fam ⊆ C.biUnion (fun q => Fam.filter fun S => h ≤ (S ∩ heavy s δ q).card) := by
    intro S hS
    have hSc : S.card = s := (mem_powersetCard.1 hS).2
    have hne : S.Nonempty := by
      rw [← card_pos, hSc]; omega
    obtain ⟨q, hqC, hq⟩ := hC ⟨unifFun S, unifFun_mem S hne⟩
    rw [mem_biUnion]
    exact ⟨q, hqC, mem_filter.2 ⟨hS, covered_inter n s h δ hδ hs hh S hSc _ q rfl hq⟩⟩
  have hcount : n.choose s ≤ C.card * (M ^ h * n.choose (s - h)) := by
    have h1 : Fam.card = n.choose s := by
      rw [hFam, card_powersetCard, card_univ, Fintype.card_fin]
    rw [← h1]
    calc Fam.card ≤ (C.biUnion (fun q => Fam.filter fun S => h ≤ (S ∩ heavy s δ q).card)).card :=
          card_le_card hsub
      _ ≤ ∑ q ∈ C, (Fam.filter fun S => h ≤ (S ∩ heavy s δ q).card).card := card_biUnion_le
      _ ≤ ∑ q ∈ C, M ^ h * n.choose (s - h) := by
          apply sum_le_sum
          intro q _
          exact count_covered n s h M _ (heavy_card n s M δ hδ hs hM q)
      _ = C.card * (M ^ h * n.choose (s - h)) := by rw [sum_const, smul_eq_mul]
  have hratio := choose_ratio n s h hhs hsn
  have hpos : 0 < n.choose (s - h) := Nat.choose_pos (by omega)
  have key : n.choose (s - h) * (n - s + 1) ^ h ≤ n.choose (s - h) * (C.card * (M * s) ^ h) := by
    calc n.choose (s - h) * (n - s + 1) ^ h ≤ n.choose s * s ^ h := hratio
      _ ≤ C.card * (M ^ h * n.choose (s - h)) * s ^ h := Nat.mul_le_mul_right _ hcount
      _ = n.choose (s - h) * (C.card * (M * s) ^ h) := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_left key hpos

end Sol424553

open Finset OMA.S_mo_424553 Sol424553 in
theorem OMA.solution : type_of% @OMA.S_mo_424553.main := by
  intro α hα d
  obtain ⟨N, hN⟩ :=
    eventually_big α hα (54 ^ (d + 1) * ((d:ℝ) + 1) ^ (2 * (d + 1))) (3 * (d + 1))
  refine ⟨N, fun n hn C hC => ?_⟩
  obtain ⟨h3, hbig⟩ := hN n hn
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast h3
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  set t := Real.log n ^ α with ht_def
  have ht : 1 ≤ t := Real.one_le_rpow hL1 hα.le
  have htpos : 0 < t := by linarith
  have hδ : Real.log n ^ (-α) = t⁻¹ := Real.rpow_neg (by linarith) α
  set s := ⌈2 * ((d:ℝ) + 1) * t⌉₊ with hs_def
  set M := ⌈2 * (s:ℝ) * t⌉₊ with hM_def
  have hs_ge : 2 * ((d:ℝ) + 1) * t ≤ s := Nat.le_ceil _
  have hs_lt : (s:ℝ) < 2 * ((d:ℝ) + 1) * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_ge : 2 * (s:ℝ) * t ≤ M := Nat.le_ceil _
  have hM_lt : (M:ℝ) < 2 * s * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK : (54 * ((d : ℝ) + 1) ^ 2 * t ^ 3) ^ (d + 1) ≤ n := by
    have e : (54 * ((d : ℝ) + 1) ^ 2 * t ^ 3) ^ (d + 1)
        = 54 ^ (d + 1) * ((d:ℝ) + 1) ^ (2 * (d + 1)) * t ^ (3 * (d + 1)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [e]
    exact hbig
  obtain ⟨hsn, hfin⟩ := final_ineq n d s M t ht hs_lt hM_lt hK
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hs2 : (2:ℝ) ≤ s := by nlinarith
  have hs1 : 1 ≤ s := by
    have : (1:ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hM1 : 1 ≤ M := by
    have : (1:ℝ) ≤ M := by nlinarith
    exact_mod_cast this
  have hh : (((d + 1 : ℕ)) : ℝ) ≤ t⁻¹ * s / 2 := by
    have h2 : 2 * ((d:ℝ) + 1) ≤ t⁻¹ * s := by
      rw [inv_mul_eq_div, le_div_iff₀ htpos]
      linarith
    push_cast
    linarith
  have hM' : 2 * (s:ℝ) / t⁻¹ ≤ M := by
    rw [div_inv_eq_mul]
    exact hM_ge
  have hC' : Cover n (1 - t⁻¹) C := by
    rw [← hδ]
    exact hC
  have hcore := core n s (d + 1) M t⁻¹ (inv_pos.2 htpos) (inv_le_one_of_one_le₀ ht) hs1 hsn
    hh hM' C hC'
  have hpos : 0 < (M * s) ^ (d + 1) := pow_pos (Nat.mul_pos hM1 hs1) _
  have hle : n ^ d * (M * s) ^ (d + 1) ≤ C.card * (M * s) ^ (d + 1) := le_trans hfin hcore
  exact Nat.le_of_mul_le_mul_right hle hpos
