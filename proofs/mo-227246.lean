import OMAStatements.S_mo_227246

namespace OMA.S_mo_227246.Pf

open Filter

/-- Rows `0, ..., s-1`, then row `a` (with `s ≤ a`). -/
def rowFun {m : ℕ} (s : ℕ) (a : Fin m) (ha : s ≤ (a : ℕ)) (i : Fin (s + 1)) : Fin m :=
  if h : (i : ℕ) < s then ⟨i, by have := a.2; omega⟩ else a

theorem rowFun_lt {m : ℕ} (s : ℕ) (a : Fin m) (ha : s ≤ (a : ℕ)) (i : Fin (s + 1))
    (hi : (i : ℕ) < s) : ((rowFun s a ha i : Fin m) : ℕ) = i := by
  unfold rowFun
  rw [dif_pos hi]

theorem rowFun_ge {m : ℕ} (s : ℕ) (a : Fin m) (ha : s ≤ (a : ℕ)) (i : Fin (s + 1))
    (hi : ¬ (i : ℕ) < s) : rowFun s a ha i = a := by
  unfold rowFun
  rw [dif_neg hi]

theorem rowFun_strictMono {m : ℕ} (s : ℕ) (a : Fin m) (ha : s ≤ (a : ℕ)) :
    StrictMono (rowFun s a ha) := by
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  have hj := j.2
  rw [Fin.lt_def]
  by_cases hj' : (j : ℕ) < s
  · have hi' : (i : ℕ) < s := lt_trans hij' hj'
    rw [rowFun_lt s a ha i hi', rowFun_lt s a ha j hj']
    exact hij'
  · have hi' : (i : ℕ) < s := by omega
    rw [rowFun_lt s a ha i hi', rowFun_ge s a ha j hj']
    omega

/-- Row embedding of `Fin (s+1)`: rows `0, ..., s-1`, then row `a` (with `s ≤ a`). -/
def rowEmb {m : ℕ} (s : ℕ) (a : Fin m) (ha : s ≤ (a : ℕ)) : Fin (s + 1) ↪o Fin m :=
  OrderEmbedding.ofStrictMono (rowFun s a ha) (rowFun_strictMono s a ha)

theorem rowEmb_lt {m : ℕ} (s : ℕ) (a : Fin m) (ha : s ≤ (a : ℕ)) (i : Fin (s + 1))
    (hi : (i : ℕ) < s) : ((rowEmb s a ha i : Fin m) : ℕ) = i :=
  rowFun_lt s a ha i hi

theorem rowEmb_ge {m : ℕ} (s : ℕ) (a : Fin m) (ha : s ≤ (a : ℕ)) (i : Fin (s + 1))
    (hi : ¬ (i : ℕ) < s) : rowEmb s a ha i = a :=
  rowFun_ge s a ha i hi

/-- Two distinct rows beyond the common prefix agree on at most `s` columns. -/
theorem agree_card_le {m s : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hD : DistinctFrom A (s + 1))
    (a b : Fin m) (ha : s ≤ (a : ℕ)) (hb : s ≤ (b : ℕ)) (hab : a ≠ b) :
    (Finset.univ.filter (fun j => A a j = A b j)).card ≤ s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show s + 1 ≤ _ from hcon)
  have key := hD (s + 1) le_rfl (rowEmb s a ha) (T.orderEmbOfFin hT) (rowEmb s b hb)
    (T.orderEmbOfFin hT) ?_
  · have h1 := congrArg (fun f => f (Fin.last s)) key.1
    rw [rowEmb_ge s a ha _ (by simp), rowEmb_ge s b hb _ (by simp)] at h1
    exact hab h1
  · ext i j
    simp only [Matrix.submatrix_apply]
    by_cases hi : (i : ℕ) < s
    · have e1 : rowEmb s a ha i = rowEmb s b hb i := by
        apply Fin.ext
        rw [rowEmb_lt s a ha i hi, rowEmb_lt s b hb i hi]
      rw [e1]
    · rw [rowEmb_ge s a ha i hi, rowEmb_ge s b hb i hi]
      have hmem : T.orderEmbOfFin hT j ∈ T := Finset.orderEmbOfFin_mem T hT j
      have h2 := hTS hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      exact h2

theorem part1 (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (hr : 0 < r) (hB : Binary A)
    (hD : DistinctFrom A r) : m ≤ 3 * r + 3 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  by_cases hm : m < s + 3
  · omega
  push Not at hm
  let a : Fin m := ⟨m - 1, by omega⟩
  let b : Fin m := ⟨m - 2, by omega⟩
  let c : Fin m := ⟨m - 3, by omega⟩
  have h1 := agree_card_le A hD a b (by show s ≤ m - 1; omega) (by show s ≤ m - 2; omega)
    (by intro h; have := congrArg Fin.val h; simp only [a, b] at this; omega)
  have h2 := agree_card_le A hD b c (by show s ≤ m - 2; omega) (by show s ≤ m - 3; omega)
    (by intro h; have := congrArg Fin.val h; simp only [b, c] at this; omega)
  have h3 := agree_card_le A hD a c (by show s ≤ m - 1; omega) (by show s ≤ m - 3; omega)
    (by intro h; have := congrArg Fin.val h; simp only [a, c] at this; omega)
  have hcov : (Finset.univ : Finset (Fin m)) ⊆
      (Finset.univ.filter (fun j => A a j = A b j)) ∪
        (Finset.univ.filter (fun j => A b j = A c j)) ∪
        (Finset.univ.filter (fun j => A a j = A c j)) := by
    intro j _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hB a j with h | h <;> rcases hB b j with h' | h' <;> rcases hB c j with h'' | h'' <;>
      simp [h, h', h'']
  have hc := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le ((Finset.univ.filter (fun j => A a j = A b j)) ∪
        (Finset.univ.filter (fun j => A b j = A c j)))
        (Finset.univ.filter (fun j => A a j = A c j))
  have hu2 := Finset.card_union_le (Finset.univ.filter (fun j => A a j = A b j))
        (Finset.univ.filter (fun j => A b j = A c j))
  rw [Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem part2 (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) : ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
        A.rank = n ∧ Binary A ∧ DistinctFrom A ⌈(n : ℝ) ^ γ⌉₊ := by
  have ht : Tendsto (fun x : ℝ => x ^ (-(1 - γ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have ht' : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - γ))) atTop (nhds 0) :=
    ht.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 - γ)) < 1 / 6 :=
    ht'.eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ n : ℕ in atTop, 13 ≤ n := eventually_ge_atTop 13
  filter_upwards [hev1, hev2] with n h1 h2
  rintro ⟨m, A, hrank, hB, hD⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpow_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hnpos γ
  have hr : 0 < ⌈(n : ℝ) ^ γ⌉₊ := Nat.ceil_pos.mpr hpow_pos
  have hm := part1 m _ A hr hB hD
  have hrk : A.rank ≤ m := Matrix.rank_le_width A
  have hceil : (⌈(n : ℝ) ^ γ⌉₊ : ℝ) < (n : ℝ) ^ γ + 1 := Nat.ceil_lt_add_one hpow_pos.le
  have hsplit : (n : ℝ) ^ γ = (n : ℝ) * (n : ℝ) ^ (-(1 - γ)) := by
    have e := Real.rpow_add hnpos 1 (-(1 - γ))
    rw [Real.rpow_one] at e
    rw [← e]
    congr 1
    ring
  have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hrank ▸ hrk)
  have hm' : (m : ℝ) ≤ 3 * (⌈(n : ℝ) ^ γ⌉₊ : ℝ) + 3 := by exact_mod_cast hm
  have h13 : (13 : ℝ) ≤ n := by exact_mod_cast h2
  have hsmall : (n : ℝ) ^ γ < n / 6 := by
    rw [hsplit]
    nlinarith
  linarith

end OMA.S_mo_227246.Pf

theorem OMA.solution : type_of% @OMA.S_mo_227246.main :=
  ⟨OMA.S_mo_227246.Pf.part1, OMA.S_mo_227246.Pf.part2⟩
