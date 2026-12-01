import OMAStatements.S_mo_497154

namespace Sol497154

open Finset Filter

open OMA.S_mo_497154

/-- The primes in the block `[a i, a (i+1))`. -/
def blk (a : ℕ → ℕ) (i : ℕ) : Finset ℕ := (Ico (a i) (a (i + 1))).filter Nat.Prime

/-- The product of the primes in block `i`. -/
def bM (a : ℕ → ℕ) (i : ℕ) : ℕ := ∏ p ∈ blk a i, p

lemma bM_ne_zero (a : ℕ → ℕ) (i : ℕ) : bM a i ≠ 0 := by
  unfold bM
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact (Finset.mem_filter.1 hp).2.ne_zero

lemma pf_pp_sub (n : ℕ) :
    (pp n).primeFactors ⊆ n.primeFactors.filter (fun p => 2 ≤ n.factorization p) := by
  intro q hq
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.1 hq
  unfold pp at hqd
  obtain ⟨p, hpA, hqpe⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 hqd
  have hpA' := hpA
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hpA'
  have hqp' : q ∣ p := hqp.dvd_of_dvd_pow hqpe
  have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpA'.1.1).1 hqp'
  rw [hqe]
  exact hpA

lemma pf_sqf_sup (n : ℕ) :
    n.primeFactors.filter (fun p => n.factorization p = 1) ⊆ (sqf n).primeFactors := by
  intro p hp
  have hp' := hp
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hp'
  rw [Nat.mem_primeFactors]
  refine ⟨hp'.1.1, ?_, ?_⟩
  · unfold sqf
    exact Finset.dvd_prod_of_mem _ hp
  · unfold sqf
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hr).1).ne_zero

lemma bad_cases (K x n : ℕ) (hn : n ∈ Ioc 0 x)
    (hb : (sqf n).primeFactors.card ≤ (pp n).primeFactors.card) :
    (∃ j ∈ Ico K (x + 1), j ^ 2 ∣ n) ∨ n.primeFactors.card ≤ 2 * K := by
  by_cases h : ∃ j ∈ Ico K (x + 1), j ^ 2 ∣ n
  · exact Or.inl h
  · right
    rw [Finset.mem_Ioc] at hn
    have hn0 : n ≠ 0 := by omega
    have h1 : (n.primeFactors.filter (fun p => n.factorization p = 1)).card
        ≤ (n.primeFactors.filter (fun p => 2 ≤ n.factorization p)).card :=
      (Finset.card_le_card (pf_sqf_sup n)).trans (hb.trans (Finset.card_le_card (pf_pp_sub n)))
    have h2 : n.primeFactors.filter (fun p => 2 ≤ n.factorization p) ⊆ range K := by
      intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      obtain ⟨⟨hpp, hpd, _⟩, hp2⟩ := hp
      rw [Finset.mem_range]
      by_contra hc
      apply h
      refine ⟨p, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        have hle := Nat.le_of_dvd hn.1 hpd
        omega
      · exact (hpp.pow_dvd_iff_le_factorization hn0).2 hp2
    have h3 : (n.primeFactors.filter (fun p => 2 ≤ n.factorization p)).card ≤ K := by
      have hc := Finset.card_le_card h2
      rwa [Finset.card_range] at hc
    have h4 : n.primeFactors ⊆ n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
        ∪ n.primeFactors.filter (fun p => n.factorization p = 1) := by
      intro p hp
      have hpos : 0 < n.factorization p := by
        have hm := Nat.mem_primeFactors.1 hp
        exact hm.1.factorization_pos_of_dvd hn0 hm.2.1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h2p : 2 ≤ n.factorization p
      · exact Or.inl ⟨hp, h2p⟩
      · exact Or.inr ⟨hp, by omega⟩
    calc n.primeFactors.card
        ≤ (n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
            ∪ n.primeFactors.filter (fun p => n.factorization p = 1)).card :=
          Finset.card_le_card h4
      _ ≤ (n.primeFactors.filter (fun p => 2 ≤ n.factorization p)).card
            + (n.primeFactors.filter (fun p => n.factorization p = 1)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * K := by omega

namespace W2

lemma blk_disj (a : ℕ → ℕ) (ha : StrictMono a) {i j : ℕ} (hij : i < j) :
    Disjoint (blk a i) (blk a j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  simp only [blk, Finset.mem_filter, Finset.mem_Ico] at hpi hpj
  have hle : a (i + 1) ≤ a j := ha.monotone (by omega)
  omega

end W2

lemma few_pf_coprime (a : ℕ → ℕ) (ha : StrictMono a) (L n : ℕ) (hn : n ≠ 0)
    (hc : n.primeFactors.card < L) : ∃ i < L, Nat.Coprime (bM a i) n := by
  by_contra h
  push Not at h
  have hne : ∀ i < L, (blk a i ∩ n.primeFactors).Nonempty := by
    intro i hi
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply h i hi
    show Nat.Coprime (bM a i) n
    unfold bM
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.1 hp).2
    rw [Nat.Prime.coprime_iff_not_dvd hpp]
    intro hd
    have hmem : p ∈ blk a i ∩ n.primeFactors :=
      Finset.mem_inter.2 ⟨hp, Nat.mem_primeFactors.2 ⟨hpp, hd, hn⟩⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  have hdisj : ((range L : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => blk a i ∩ n.primeFactors) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact Disjoint.mono inter_subset_left inter_subset_left (W2.blk_disj a ha h1)
    · exact Disjoint.mono inter_subset_left inter_subset_left (W2.blk_disj a ha h1).symm
  have hsub : (range L).biUnion (fun i => blk a i ∩ n.primeFactors) ⊆ n.primeFactors := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨i, _, hi⟩ := hp
    exact (Finset.mem_inter.1 hi).2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  have hsum : ∑ i ∈ range L, 1 ≤ ∑ i ∈ range L, (blk a i ∩ n.primeFactors).card := by
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.card_pos.2 (hne i (Finset.mem_range.1 hi))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  omega

namespace W3

lemma inv_sq_sum (K x : ℕ) (hK : 1 ≤ K) :
    (∑ j ∈ Ico K (x + 1), ((j : ℝ) ^ 2)⁻¹) ≤ 2 / (K : ℝ) := by
  have hsub : Ico K (x + 1) ⊆ Ioo (K - 1) (x + 1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Ioo]
    constructor
    · omega
    · exact hj.2
  have h1 : (∑ j ∈ Ico K (x + 1), ((j : ℝ) ^ 2)⁻¹)
      ≤ ∑ j ∈ Ioo (K - 1) (x + 1), ((j : ℝ) ^ 2)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _
    positivity
  have h2 : (∑ j ∈ Ioo (K - 1) (x + 1), ((j : ℝ) ^ 2)⁻¹) ≤ 2 / (((K - 1 : ℕ) : ℝ) + 1) :=
    sum_Ioo_inv_sq_le (K - 1) (x + 1)
  have h3 : (((K - 1 : ℕ) : ℝ) + 1) = (K : ℝ) := by
    rw [Nat.cast_sub hK]
    push_cast
    ring
  rw [h3] at h2
  exact le_trans h1 h2

end W3

lemma count_sq (K x : ℕ) (hK : 1 ≤ K) :
    (((Ioc 0 x).filter (fun n => ∃ j ∈ Ico K (x + 1), j ^ 2 ∣ n)).card : ℝ)
      ≤ 2 / (K : ℝ) * x := by
  have hsub : (Ioc 0 x).filter (fun n => ∃ j ∈ Ico K (x + 1), j ^ 2 ∣ n) ⊆
      (Ico K (x + 1)).biUnion (fun j => (Ioc 0 x).filter (fun n => j ^ 2 ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hn1, j, hj, hd⟩ := hn
    rw [Finset.mem_biUnion]
    exact ⟨j, hj, Finset.mem_filter.2 ⟨hn1, hd⟩⟩
  have hA : ((Ioc 0 x).filter (fun n => ∃ j ∈ Ico K (x + 1), j ^ 2 ∣ n)).card ≤
      ((Ico K (x + 1)).biUnion (fun j => (Ioc 0 x).filter (fun n => j ^ 2 ∣ n))).card :=
    Finset.card_le_card hsub
  have hB : ((Ico K (x + 1)).biUnion (fun j => (Ioc 0 x).filter (fun n => j ^ 2 ∣ n))).card ≤
      ∑ j ∈ Ico K (x + 1), ((Ioc 0 x).filter (fun n => j ^ 2 ∣ n)).card :=
    Finset.card_biUnion_le
  have hC : ∑ j ∈ Ico K (x + 1), ((Ioc 0 x).filter (fun n => j ^ 2 ∣ n)).card =
      ∑ j ∈ Ico K (x + 1), x / j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    exact Nat.Ioc_filter_dvd_card_eq_div x (j ^ 2)
  have h1 : ((Ioc 0 x).filter (fun n => ∃ j ∈ Ico K (x + 1), j ^ 2 ∣ n)).card ≤
      ∑ j ∈ Ico K (x + 1), x / j ^ 2 := by
    rw [← hC]
    exact le_trans hA hB
  have h2 : (((Ioc 0 x).filter (fun n => ∃ j ∈ Ico K (x + 1), j ^ 2 ∣ n)).card : ℝ) ≤
      ∑ j ∈ Ico K (x + 1), ((x / j ^ 2 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast h1
  have h3 : ∑ j ∈ Ico K (x + 1), ((x / j ^ 2 : ℕ) : ℝ)
      ≤ ∑ j ∈ Ico K (x + 1), (x : ℝ) * ((j : ℝ) ^ 2)⁻¹ := by
    apply Finset.sum_le_sum
    intro j _
    have hj := Nat.cast_div_le (α := ℝ) (m := x) (n := j ^ 2)
    rw [Nat.cast_pow] at hj
    rw [← div_eq_mul_inv]
    exact hj
  have h4 : ∑ j ∈ Ico K (x + 1), (x : ℝ) * ((j : ℝ) ^ 2)⁻¹ ≤ (x : ℝ) * (2 / (K : ℝ)) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left (W3.inv_sq_sum K x hK)
    positivity
  have h5 : (x : ℝ) * (2 / (K : ℝ)) = 2 / (K : ℝ) * x := by ring
  rw [← h5]
  exact le_trans h2 (le_trans h3 h4)

namespace W5

lemma Ioc_eq_Ico (x : ℕ) : Ioc 0 x = Ico 1 (1 + x) := by
  ext n
  simp
  omega

end W5

lemma count_coprime (M x : ℕ) (hM : M ≠ 0) :
    (((Ioc 0 x).filter (fun n => Nat.Coprime M n)).card : ℝ)
      ≤ (Nat.totient M : ℝ) / M * x + M := by
  rw [W5.Ioc_eq_Ico]
  have h1 := Nat.Ico_filter_coprime_le (a := M) 1 x hM
  have hcard : (((Ico 1 (1 + x)).filter (fun n => Nat.Coprime M n)).card : ℝ)
      ≤ (Nat.totient M : ℝ) * (((x / M : ℕ) : ℝ) + 1) := by
    exact_mod_cast h1
  have h2 : ((x / M : ℕ) : ℝ) ≤ (x : ℝ) / M := Nat.cast_div_le
  have h3 : (Nat.totient M : ℝ) ≤ M := by exact_mod_cast Nat.totient_le M
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  calc _ ≤ (Nat.totient M : ℝ) * (((x / M : ℕ) : ℝ) + 1) := hcard
    _ ≤ (Nat.totient M : ℝ) * ((x : ℝ) / M + 1) := by gcongr
    _ = (Nat.totient M : ℝ) / M * x + Nat.totient M := by
      field_simp
    _ ≤ _ := by linarith

lemma totient_blk (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    (Nat.totient (∏ p ∈ B, p) : ℝ) / ((∏ p ∈ B, p : ℕ) : ℝ) = ∏ p ∈ B, (1 - (p : ℝ)⁻¹) := by
  have hne : (∏ p ∈ B, p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (hB p hp).ne_zero
  have hq := Nat.totient_eq_mul_prod_factors (∏ p ∈ B, p)
  rw [Nat.primeFactors_prod hB] at hq
  have hr : (Nat.totient (∏ p ∈ B, p) : ℝ)
      = ((∏ p ∈ B, p : ℕ) : ℝ) * ∏ p ∈ B, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (Rat.cast : ℚ → ℝ) hq
    push_cast at h ⊢
    exact h
  have hpos : ((∏ p ∈ B, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hne
  rw [hr, mul_div_cancel_left₀ _ hpos]

namespace W4

lemma sum_inv_large (C : ℝ) (a : ℕ) :
    ∃ b, a < b ∧ C ≤ ∑ p ∈ (Ico a b).filter Nat.Prime, (p : ℝ)⁻¹ := by
  set f : ℕ → ℝ := Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) with hf
  have hnn : ∀ n, 0 ≤ f n := by
    intro n
    apply Set.indicator_nonneg
    intro x _
    positivity
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).1 not_summable_one_div_on_primes
  obtain ⟨b, hb1, hb2⟩ :=
    ((tendsto_atTop.1 ht (C + ∑ i ∈ range a, f i)).and (eventually_gt_atTop a)).exists
  refine ⟨b, hb2, ?_⟩
  have h1 : ∑ p ∈ (Ico a b).filter Nat.Prime, (p : ℝ)⁻¹ = ∑ i ∈ Ico a b, f i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : i.Prime
    · simp [hf, hp]
    · simp [hf, hp]
  have h2 : ∑ i ∈ range a, f i + ∑ i ∈ Ico a b, f i = ∑ i ∈ range b, f i :=
    Finset.sum_range_add_sum_Ico f hb2.le
  rw [h1]
  linarith

lemma factor_le (p : ℕ) : 1 - (p : ℝ)⁻¹ ≤ Real.exp (-(p : ℝ)⁻¹) := by
  have := Real.add_one_le_exp (-(p : ℝ)⁻¹)
  linarith

lemma factor_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ 1 - (p : ℝ)⁻¹ := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith

end W4

lemma block_exists (δ : ℝ) (hδ : 0 < δ) (a : ℕ) :
    ∃ b, a < b ∧ ∏ p ∈ (Ico a b).filter Nat.Prime, (1 - (p : ℝ)⁻¹) ≤ δ := by
  obtain ⟨b, hab, hb⟩ := W4.sum_inv_large (-Real.log δ) a
  refine ⟨b, hab, ?_⟩
  calc ∏ p ∈ (Ico a b).filter Nat.Prime, (1 - (p : ℝ)⁻¹)
      ≤ ∏ p ∈ (Ico a b).filter Nat.Prime, Real.exp (-(p : ℝ)⁻¹) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact W4.factor_nonneg p (Finset.mem_filter.1 hp).2
        · intro p _
          exact W4.factor_le p
    _ = Real.exp (-∑ p ∈ (Ico a b).filter Nat.Prime, (p : ℝ)⁻¹) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ Real.exp (Real.log δ) := by
        apply Real.exp_le_exp.2
        linarith
    _ = δ := Real.exp_log hδ

lemma blocks_exist (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ i, ∏ p ∈ blk a i, (1 - (p : ℝ)⁻¹) ≤ δ := by
  choose g hg using block_exists δ hδ
  refine ⟨fun i => g^[i] 0, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    show g^[n] 0 < g^[n + 1] 0
    rw [Function.iterate_succ_apply']
    exact (hg _).1
  · intro i
    unfold blk
    show ∏ p ∈ (Ico (g^[i] 0) (g^[i + 1] 0)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) ≤ δ
    rw [Function.iterate_succ_apply']
    exact (hg _).2

lemma key (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ x : ℕ,
    (((Ioc 0 x).filter
      (fun n => (sqf n).primeFactors.card ≤ (pp n).primeFactors.card)).card : ℝ)
      ≤ ε * x + C := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 1 ≤ K := by
    have : 0 < K := by exact_mod_cast hKpos
    omega
  have hKe : 4 < (K : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hK
  have hK2 : 2 / (K : ℝ) ≤ ε / 2 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]
    linarith
  set L := 2 * K + 1 with hL
  have hLpos : (0 : ℝ) < L := by positivity
  obtain ⟨a, ha, hprod⟩ := blocks_exist (ε / (2 * L)) (by positivity)
  refine ⟨∑ i ∈ range L, (bM a i : ℝ), fun x => ?_⟩
  have hsub : (Ioc 0 x).filter
      (fun n => (sqf n).primeFactors.card ≤ (pp n).primeFactors.card)
      ⊆ (Ioc 0 x).filter (fun n => ∃ j ∈ Ico K (x + 1), j ^ 2 ∣ n) ∪
        (range L).biUnion (fun i => (Ioc 0 x).filter (fun n => Nat.Coprime (bM a i) n)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases bad_cases K x n hn.1 hn.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hn.1, h⟩)
    · have hn0 : n ≠ 0 := by
        have := (Finset.mem_Ioc.1 hn.1).1
        omega
      obtain ⟨i, hi, hc⟩ := few_pf_coprime a ha L n hn0 (by omega)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, Finset.mem_filter.2 ⟨hn.1, hc⟩⟩)
  have h1 := count_sq K x hK1
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have h2 : ∀ i, (((Ioc 0 x).filter (fun n => Nat.Coprime (bM a i) n)).card : ℝ)
      ≤ ε / (2 * L) * x + bM a i := by
    intro i
    have hc := count_coprime (bM a i) x (bM_ne_zero a i)
    have ht : (Nat.totient (bM a i) : ℝ) / (bM a i : ℝ) ≤ ε / (2 * L) := by
      unfold bM
      rw [totient_blk (blk a i) (fun p hp => (Finset.mem_filter.1 hp).2)]
      exact hprod i
    calc _ ≤ _ := hc
      _ ≤ ε / (2 * L) * x + bM a i := by gcongr
  have hc1 : ((Ioc 0 x).filter
      (fun n => (sqf n).primeFactors.card ≤ (pp n).primeFactors.card)).card
      ≤ ((Ioc 0 x).filter (fun n => ∃ j ∈ Ico K (x + 1), j ^ 2 ∣ n)).card +
        ∑ i ∈ range L, ((Ioc 0 x).filter (fun n => Nat.Coprime (bM a i) n)).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hc2 : (((Ioc 0 x).filter
      (fun n => (sqf n).primeFactors.card ≤ (pp n).primeFactors.card)).card : ℝ)
      ≤ (((Ioc 0 x).filter (fun n => ∃ j ∈ Ico K (x + 1), j ^ 2 ∣ n)).card : ℝ) +
        ∑ i ∈ range L, (((Ioc 0 x).filter (fun n => Nat.Coprime (bM a i) n)).card : ℝ) := by
    exact_mod_cast hc1
  have hc3 : ∑ i ∈ range L, (((Ioc 0 x).filter (fun n => Nat.Coprime (bM a i) n)).card : ℝ)
      ≤ ∑ i ∈ range L, (ε / (2 * L) * x + bM a i) :=
    Finset.sum_le_sum (fun i _ => h2 i)
  have hc4 : ∑ i ∈ range L, (ε / (2 * L) * x + (bM a i : ℝ))
      = ε / 2 * x + ∑ i ∈ range L, (bM a i : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hc5 : 2 / (K : ℝ) * x ≤ ε / 2 * x := mul_le_mul_of_nonneg_right hK2 hx0
  linarith

theorem main_proof :
    Filter.Tendsto (fun x : ℕ => (cnt x : ℝ) / x) Filter.atTop (nhds 1) := by
  have hup : ∀ x : ℕ, (cnt x : ℝ) ≤ x := by
    intro x
    have : cnt x ≤ x := by
      unfold cnt
      calc _ ≤ (Icc 2 x).card := Finset.card_filter_le _ _
        _ = x + 1 - 2 := Nat.card_Icc 2 x
        _ ≤ x := by omega
    exact_mod_cast this
  have hlow : ∀ x : ℕ, (x : ℝ) - 1 - (((Ioc 0 x).filter
      (fun n => (sqf n).primeFactors.card ≤ (pp n).primeFactors.card)).card : ℝ) ≤ cnt x := by
    intro x
    have h1 := Finset.card_filter_add_card_filter_not (s := Icc 2 x)
      (fun n => (pp n).primeFactors.card < (sqf n).primeFactors.card)
    have h2 : ((Icc 2 x).filter
        (fun n => ¬ (pp n).primeFactors.card < (sqf n).primeFactors.card)).card
        ≤ ((Ioc 0 x).filter
          (fun n => (sqf n).primeFactors.card ≤ (pp n).primeFactors.card)).card := by
      apply Finset.card_le_card
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, not_lt] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    have h3 : (Icc 2 x).card = x + 1 - 2 := Nat.card_Icc 2 x
    have h4 : x ≤ cnt x + 1 + ((Ioc 0 x).filter
        (fun n => (sqf n).primeFactors.card ≤ (pp n).primeFactors.card)).card := by
      unfold cnt
      omega
    have h5 : (x : ℝ) ≤ cnt x + 1 + (((Ioc 0 x).filter
        (fun n => (sqf n).primeFactors.card ≤ (pp n).primeFactors.card)).card : ℝ) := by
      exact_mod_cast h4
    linarith
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨C, hC⟩ := key (e / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C + 2) / e)
  refine ⟨N + 1, fun x hx => ?_⟩
  have hxpos : (0 : ℝ) < x := by
    have : 0 < x := by omega
    exact_mod_cast this
  have hxN : (N : ℝ) < x := by
    have : N < x := by omega
    exact_mod_cast this
  have hx' : 2 * (C + 2) < e * x := by
    have := (div_lt_iff₀ he).1 (lt_trans hN hxN)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hl := hlow x
    have hc := hC x
    have hq : (1 - e) * x < cnt x := by nlinarith
    have : 1 - e < (cnt x : ℝ) / x := by rwa [lt_div_iff₀ hxpos]
    linarith
  · have : (cnt x : ℝ) / x ≤ 1 := by
      rw [div_le_one hxpos]
      exact hup x
    linarith

end Sol497154

theorem OMA.solution : type_of% @OMA.S_mo_497154.main := by
  exact Sol497154.main_proof
