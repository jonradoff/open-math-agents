import OMAStatements.S_mo_382503

namespace OMA.S_mo_382503.Pf
open Finset PowerSeries Matrix OMA.S_mo_382503

lemma complete_one {R : Type*} [CommRing R] (n : ℕ) : complete [(1 : R)] n = 1 := by
  simp only [complete, one_pow, one_mul]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro j hj
    have hj' := Finset.mem_range.1 hj
    have : n - j ≠ 0 := by omega
    simp [this]

lemma schur_one_single {R : Type*} [CommRing R] (k : ℕ) : schur [(1 : R)] [k] = 1 := by
  unfold schur
  letI : Unique (Fin [k].length) := inferInstanceAs (Unique (Fin 1))
  rw [Matrix.det_unique]
  simp [complete_one]

lemma schur_one_two {R : Type*} [CommRing R] (s : List ℕ) (hs : 2 ≤ s.length)
    (hpos : ∀ k ∈ s, 0 < k) : schur [(1 : R)] s = 0 := by
  unfold schur
  apply Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
  · simp [Fin.ext_iff]
  · funext j
    have h1 : 0 < s.get ⟨1, by omega⟩ := hpos _ (List.get_mem _ _)
    simp only [Matrix.of_apply, complete_one]
    rw [if_pos, if_pos]
    · show 1 ≤ s.get ⟨1, by omega⟩ + j.val
      omega
    · show 0 ≤ s.get ⟨0, by omega⟩ + j.val
      omega

lemma rows_pos {n : ℕ} (p : Nat.Partition n) : ∀ k ∈ rows p, 0 < k := by
  intro k hk
  unfold rows at hk
  rw [Multiset.mem_sort] at hk
  exact p.parts_pos hk

lemma rows_indiscrete {d : ℕ} (hd : d ≠ 0) : rows (Nat.Partition.indiscrete d) = [d] := by
  unfold rows
  rw [Nat.Partition.indiscrete_parts hd, Multiset.sort_singleton]

lemma two_le_rows {d : ℕ} (hd : d ≠ 0) (p : Nat.Partition d)
    (hp : p ≠ Nat.Partition.indiscrete d) : 2 ≤ (rows p).length := by
  unfold rows
  rw [Multiset.length_sort]
  by_contra h
  have hc : Multiset.card p.parts = 0 ∨ Multiset.card p.parts = 1 := by omega
  rcases hc with hc | hc
  · have h0 : p.parts = 0 := Multiset.card_eq_zero.1 hc
    have hs := p.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    exact hd hs.symm
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 hc
    apply hp
    have hs := p.parts_sum
    rw [ha, Multiset.sum_singleton] at hs
    ext1
    rw [ha, Nat.Partition.indiscrete_parts hd, hs]

section general
variable {K : Type*} [Field K] [CharZero K]

lemma model_diag (G : PowerSeries K) (d : ℕ) (hd : d ≠ 0) :
    model G d d [1] [1] = embed (content G 0 [d]) := by
  simp only [model]
  rw [if_pos trivial, Finset.sum_eq_single (Nat.Partition.indiscrete d)]
  · rw [rows_indiscrete hd, schur_one_single, one_mul, one_mul]
  · intro p _ hp
    rw [schur_one_two (rows p) (two_le_rows hd p hp) (rows_pos p)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma content_one (G : PowerSeries K) : content G 0 [1] = C (constantCoeff G) := by
  simp [content, rescale_zero]

lemma content_two (G : PowerSeries K) : content G 0 [2] = C (constantCoeff G) * G := by
  simp [content, Finset.prod_range_succ, rescale_zero, rescale_one]

lemma embed_coeff (F : PowerSeries K) (n : ℕ) : (embed F).coeff (n : ℤ) = coeff n F :=
  HahnSeries.ofPowerSeries_apply_coeff F n

lemma model_one (G : PowerSeries K) : model G 1 1 [1] [1] = embed (C (constantCoeff G)) := by
  rw [model_diag G 1 one_ne_zero, content_one]

lemma model_two (G : PowerSeries K) : model G 2 2 [1] [1] = embed (C (constantCoeff G) * G) := by
  rw [model_diag G 2 two_ne_zero, content_two]

open Classical in
lemma candidate_model (G : PowerSeries K) :
    candidate (model G) = if constantCoeff G = 0 then 0 else G := by
  have hv : (model G 1 1 [1] [1]).coeff 0 = constantCoeff G := by
    rw [model_one]
    have := embed_coeff (C (constantCoeff G)) 0
    simpa using this
  ext n
  unfold candidate reconstruct
  rw [coeff_mk, hv, model_two, embed_coeff, coeff_C_mul]
  split_ifs with h
  · simp [h]
  · field_simp

lemma content_zero_head (G : PowerSeries K) (hG : constantCoeff G = 0) (k : ℕ) (hk : 0 < k)
    (ks : List ℕ) : content G 0 (k :: ks) = 0 := by
  simp only [content]
  rw [Finset.prod_eq_zero (Finset.mem_range.2 hk), zero_mul]
  simp [rescale_zero, hG]

lemma model_eq_model_zero (G : PowerSeries K) (hG : constantCoeff G = 0) :
    model G = model 0 := by
  funext d e x y
  simp only [model]
  split_ifs with h
  · apply Finset.sum_congr rfl
    intro p _
    have hc : content G 0 (rows p) = content (0 : PowerSeries K) 0 (rows p) := by
      have hpos := rows_pos p
      generalize rows p = l at hpos ⊢
      cases l with
      | nil => rfl
      | cons k ks =>
        have hk : 0 < k := hpos k (by simp)
        rw [content_zero_head G hG k hk, content_zero_head 0 (by simp) k hk]
    rw [hc]
  · rfl

lemma model_candidate_model (G : PowerSeries K) : model (candidate (model G)) = model G := by
  rw [candidate_model]
  split_ifs with h
  · exact (model_eq_model_zero G h).symm
  · rfl

lemma coeff_realize (F : Series K) (x y : List (Laurent K)) (d e : ℕ) :
    coeff e (coeff d (realize F x y)) = F d e x y := by
  simp [realize, coeff_mk]

lemma coeff_realize_pow (A : Series K) (x y : List (Laurent K)) (r : ℕ) :
    ∀ d e, coeff e (coeff d ((realize A x y) ^ r)) = convolutionPower A r d e x y := by
  induction r with
  | zero =>
    intro d e
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      simp [convolutionPower, coeff_one]
    · simp [convolutionPower, coeff_one, hd.ne']
  | succ r ih =>
    intro d e
    rw [pow_succ', coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [convolutionPower, mulSlice]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [ih, coeff_realize]

end general

lemma coeff_pow_eq_zero_of_lt {S : Type*} [CommRing S] (a : PowerSeries S)
    (ha : constantCoeff a = 0) {d r : ℕ} (h : d < r) : coeff d (a ^ r) = 0 := by
  have hX : (X : PowerSeries S) ∣ a := X_dvd_iff.2 ha
  have hXr : (X : PowerSeries S) ^ r ∣ a ^ r := pow_dvd_pow_of_dvd hX r
  exact X_pow_dvd_iff.1 hXr d h

theorem part1 (A : Series ℂ) : (∃ G : PowerSeries ℂ, expSlices A = model G) ↔
    expSlices A = model (candidate (expSlices A)) := by
  constructor
  · rintro ⟨G, hG⟩
    rw [hG, model_candidate_model]
  · intro h
    exact ⟨_, h⟩

theorem part2 (A : Series ℂ) (x y : List (Laurent ℂ)) (hA : ∀ e, A 0 e x y = 0) :
    realize (expSlices A) x y = (exponentialKernel (K := ℂ)).subst (realize A x y) := by
  have ha0 : constantCoeff (realize A x y) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    ext e
    simp [realize, hA]
  have hsub : HasSubst (realize A x y) := HasSubst.of_constantCoeff_zero' ha0
  refine PowerSeries.ext fun d => PowerSeries.ext fun e => ?_
  rw [coeff_subst' hsub, finsum_eq_sum_of_support_subset (s := range (d + 1))]
  · rw [map_sum, coeff_realize]
    simp only [expSlices]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_eq_mul, exponentialKernel, coeff_map, coeff_exp, scalarHom, RingHom.comp_apply,
      RingHom.comp_apply, coeff_C_mul, coeff_realize_pow]
    congr 1
    unfold embed
    simp
  · intro r hr
    rw [Function.mem_support] at hr
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    apply hr
    rw [coeff_pow_eq_zero_of_lt _ ha0 (by omega), smul_zero]

theorem part3 (g d : ℕ) (q : ℂ) :
    (numerator g q).coeff d = if g = 0 ∧ d = 2 then q ^ 2 else 0 := by
  unfold numerator
  by_cases hg : g = 0
  · subst hg
    rw [if_pos rfl, Polynomial.coeff_C_mul_X_pow]
    simp
  · simp [hg]

theorem part4 (g : ℕ) (q : ℂ) : Differentiable ℂ (fun z : ℂ => (numerator g q).eval z) :=
  Polynomial.differentiable _

lemma expSlices_counter_one :
    expSlices (counterInput (K := ℂ)) 1 1 [1] [1] = 0 := by
  simp [expSlices, convolutionPower, mulSlice, counterInput, Finset.sum_range_succ]

lemma expSlices_counter_two :
    expSlices (counterInput (K := ℂ)) 2 2 [1] [1] = parameter := by
  simp [expSlices, convolutionPower, mulSlice, counterInput, Finset.sum_range_succ, embed]

theorem part5 : ¬ ∃ G : PowerSeries ℂ, expSlices counterInput = model G := by
  rintro ⟨G, hG⟩
  have h1 := congrFun (congrFun (congrFun (congrFun hG 1) 1) [1]) [1]
  have h2 := congrFun (congrFun (congrFun (congrFun hG 2) 2) [1]) [1]
  rw [expSlices_counter_one, model_one] at h1
  rw [expSlices_counter_two, model_two] at h2
  have hG0 : constantCoeff G = 0 := by
    have := congrArg (fun v : Laurent ℂ => v.coeff ((0 : ℕ) : ℤ)) h1
    simp only [embed_coeff] at this
    simp at this
    exact this.symm
  rw [hG0, map_zero, zero_mul] at h2
  have hp : (parameter : Laurent ℂ) ≠ 0 := by
    intro h
    have := congrArg (fun v : Laurent ℂ => v.coeff ((1 : ℕ) : ℤ)) h
    simp only [parameter, embed_coeff] at this
    simp at this
  apply hp
  rw [h2]
  simp [embed]

end OMA.S_mo_382503.Pf

theorem OMA.solution : type_of% @OMA.S_mo_382503.main := by
  exact ⟨OMA.S_mo_382503.Pf.part1, OMA.S_mo_382503.Pf.part2, OMA.S_mo_382503.Pf.part3,
    OMA.S_mo_382503.Pf.part4, OMA.S_mo_382503.Pf.part5⟩
