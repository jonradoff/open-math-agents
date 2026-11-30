import OMAStatements.S_mo_393373

namespace P393373

open OMA.S_mo_393373

structure St where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

noncomputable def step (r : ℝ) (s : St) : St :=
  if ((s.a : ℝ) + s.c) < r * ((s.b : ℝ) + s.d) then ⟨s.a + s.c, s.b + s.d, s.c, s.d⟩
  else ⟨s.a, s.b, s.a + s.c, s.b + s.d⟩

noncomputable def sb (r : ℝ) : ℕ → St
  | 0 => ⟨0, 1, 1, 1⟩
  | t+1 => step r (sb r t)

def Good (r : ℝ) (s : St) : Prop :=
  s.b * s.c = s.a * s.d + 1 ∧ (s.a : ℝ) < r * s.b ∧ r * s.d < s.c ∧ 0 < s.b ∧ 0 < s.d

abbrev drop (r : ℝ) (s : St) : Prop :=
  |r - ((s.a : ℝ) + s.c) / ((s.b : ℝ) + s.d)| < r - (s.a : ℝ) / s.b ∧
  |r - ((s.a : ℝ) + s.c) / ((s.b : ℝ) + s.d)| < (s.c : ℝ) / s.d - r

noncomputable def cnt (r : ℝ) : ℕ → ℕ
  | 0 => 0
  | t+1 => cnt r t + if drop r (sb r t) then 1 else 0

lemma irr_ne {r : ℝ} (hr : Irrational r) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    r * (n : ℝ) ≠ (m : ℝ) :=
  (hr.mul_natCast (by omega)).ne_nat m

lemma good_step {r : ℝ} (hr : Irrational r) {s : St} (h : Good r s) : Good r (step r s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold step
  split_ifs with hc
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (s.b + s.d) * s.c = (s.a + s.c) * s.d + 1
      rw [add_mul, add_mul, h1]; ring
    · show ((s.a + s.c : ℕ) : ℝ) < r * ((s.b + s.d : ℕ) : ℝ)
      push_cast; exact hc
    · exact h3
    · show 0 < s.b + s.d
      omega
    · exact h5
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show s.b * (s.a + s.c) = s.a * (s.b + s.d) + 1
      rw [mul_add, mul_add, h1]; ring
    · exact h2
    · show r * ((s.b + s.d : ℕ) : ℝ) < ((s.a + s.c : ℕ) : ℝ)
      have hne := irr_ne hr (n := s.b + s.d) (by omega) (s.a + s.c)
      push_cast at hne ⊢
      exact lt_of_le_of_ne (not_lt.mp hc) hne
    · exact h4
    · show 0 < s.b + s.d
      omega

lemma sb_good {r : ℝ} (hr : Irrational r) (h0 : 0 < r) (h1 : r < 1) :
    ∀ t, Good r (sb r t)
  | 0 => by
    show Good r ⟨0, 1, 1, 1⟩
    refine ⟨rfl, ?_, ?_, Nat.one_pos, Nat.one_pos⟩
    · show ((0 : ℕ) : ℝ) < r * ((1 : ℕ) : ℝ)
      simpa using h0
    · show r * ((1 : ℕ) : ℝ) < ((1 : ℕ) : ℝ)
      simpa using h1
  | t+1 => good_step hr (sb_good hr h0 h1 t)

lemma max_step (r : ℝ) (s : St) : max (step r s).b (step r s).d = s.b + s.d := by
  unfold step
  split_ifs
  · show max (s.b + s.d) s.d = s.b + s.d
    omega
  · show max s.b (s.b + s.d) = s.b + s.d
    omega

lemma max_sb (r : ℝ) : ∀ t, max (sb r t).b (sb r t).d ≤ 2 ^ t
  | 0 => by
    show max 1 1 ≤ 2 ^ 0
    norm_num
  | t+1 => by
    show max (step r (sb r t)).b (step r (sb r t)).d ≤ 2 ^ (t+1)
    rw [max_step, pow_succ]
    have h := max_sb r t
    have hb := le_max_left (sb r t).b (sb r t).d
    have hd := le_max_right (sb r t).b (sb r t).d
    generalize 2 ^ t = M at *
    omega

lemma hsubdiv (r x y : ℝ) (hy : 0 < y) : r - x / y = (r * y - x) / y := by
  field_simp

lemma alpha_le (r : ℝ) {n : ℕ} (hn : 0 < n) (p : ℤ) : alpha r n ≤ |r - (p : ℝ) / n| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold alpha
  rw [hsubdiv r _ _ hn', hsubdiv r _ _ hn', abs_div, abs_div, abs_of_pos hn']
  exact (div_le_div_iff_of_pos_right hn').2 (round_le (r * (n : ℝ)) p)

lemma farey {r : ℝ} {s : St} (h : Good r s) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < s.b + s.d) :
    r - (s.a : ℝ) / s.b ≤ alpha r m ∨ (s.c : ℝ) / s.d - r ≤ alpha r m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hal : alpha r m = |r - ((round (r * (m : ℝ)) : ℤ) : ℝ) / m| := rfl
  generalize round (r * (m : ℝ)) = p at hal
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  have hb' : (0 : ℝ) < s.b := by exact_mod_cast h4
  have hd' : (0 : ℝ) < s.d := by exact_mod_cast h5
  rw [hal]
  by_cases hA : (p : ℝ) * s.b ≤ s.a * m
  · left
    have : (p : ℝ) / m ≤ s.a / s.b := by rw [div_le_div_iff₀ hm' hb']; linarith
    calc r - s.a / s.b ≤ r - p / m := by linarith
      _ ≤ |r - p / m| := le_abs_self _
  by_cases hC : (s.c : ℝ) * m ≤ p * s.d
  · right
    have : (s.c : ℝ) / s.d ≤ p / m := by rw [div_le_div_iff₀ hd' hm']; linarith
    calc (s.c : ℝ) / s.d - r ≤ p / m - r := by linarith
      _ ≤ |r - p / m| := by rw [abs_sub_comm]; exact le_abs_self _
  exfalso
  push Not at hA hC
  have hA' : (s.a : ℤ) * m < p * s.b := by exact_mod_cast hA
  have hC' : p * s.d < (s.c : ℤ) * m := by exact_mod_cast hC
  have h1' : (s.b : ℤ) * s.c = s.a * s.d + 1 := by exact_mod_cast h1
  have hm2 : (m : ℤ) < s.b + s.d := by exact_mod_cast hm
  have hb0 : (0 : ℤ) ≤ s.b := by positivity
  have hd0 : (0 : ℤ) ≤ s.d := by positivity
  have e : (m : ℤ) = s.b * (s.c * m - p * s.d) + s.d * (p * s.b - s.a * m) := by
    linear_combination (-(m : ℤ)) * h1'
  nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ s.c * m - p * s.d by linarith) hb0,
    mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ p * s.b - s.a * m by linarith) hd0]

lemma record {r : ℝ} {s : St} (h : Good r s) (hd : drop r s) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m < s.b + s.d) : alpha r (s.b + s.d) < alpha r m := by
  have hpos : 0 < s.b + s.d := by omega
  have h1 := alpha_le r hpos ((s.a + s.c : ℕ) : ℤ)
  push_cast at h1
  obtain ⟨hd1, hd2⟩ := hd
  rcases farey h hm1 hm with h2 | h2 <;> linarith

lemma chain {r : ℝ} (hr : Irrational r) (h0 : 0 < r) (h1 : r < 1) :
    ∀ t, 1 ≤ appr r (cnt r t) ∧ appr r (cnt r t) ≤ max (sb r t).b (sb r t).d
  | 0 => by
    show 1 ≤ appr r 0 ∧ appr r 0 ≤ max 1 1
    exact ⟨le_refl 1, le_refl 1⟩
  | t+1 => by
    obtain ⟨ih1, ih2⟩ := chain hr h0 h1 t
    have hg := sb_good hr h0 h1 t
    have hmx : max (sb r (t+1)).b (sb r (t+1)).d = (sb r t).b + (sb r t).d :=
      max_step r (sb r t)
    rw [hmx]
    have hb := hg.2.2.2.1
    have hd := hg.2.2.2.2
    by_cases hdr : drop r (sb r t)
    · have hc : cnt r (t+1) = cnt r t + 1 := by
        show cnt r t + (if drop r (sb r t) then 1 else 0) = cnt r t + 1
        rw [if_pos hdr]
      rw [hc]
      have hlt : appr r (cnt r t) < (sb r t).b + (sb r t).d := by omega
      have hmem : (sb r t).b + (sb r t).d ∈
          {m : ℕ | appr r (cnt r t) ≤ m ∧ alpha r m < alpha r (appr r (cnt r t))} :=
        ⟨hlt.le, record hg hdr ih1 hlt⟩
      have happ : appr r (cnt r t + 1) =
          sInf {m : ℕ | appr r (cnt r t) ≤ m ∧ alpha r m < alpha r (appr r (cnt r t))} := rfl
      rw [happ]
      refine ⟨?_, Nat.sInf_le hmem⟩
      have := (Nat.sInf_mem ⟨_, hmem⟩).1
      omega
    · have hc : cnt r (t+1) = cnt r t := by
        show cnt r t + (if drop r (sb r t) then 1 else 0) = cnt r t
        rw [if_neg hdr, Nat.add_zero]
      rw [hc]
      exact ⟨ih1, by omega⟩

lemma cnt_mono (r : ℝ) (t : ℕ) : ∀ n, cnt r t ≤ cnt r (t + n)
  | 0 => le_refl _
  | n+1 => by
    show cnt r t ≤ cnt r (t + n) + (if drop r (sb r (t + n)) then 1 else 0)
    exact le_trans (cnt_mono r t n) (Nat.le_add_right _ _)

lemma cnt_run (r : ℝ) (t : ℕ) : ∀ n, (∀ j, j < n → drop r (sb r (t + j))) →
    cnt r t + n ≤ cnt r (t + n)
  | 0 => fun _ => le_refl _
  | n+1 => by
    intro H
    show cnt r t + (n+1) ≤ cnt r (t + n) + (if drop r (sb r (t + n)) then 1 else 0)
    rw [if_pos (H n (by omega))]
    have := cnt_run r t n (fun j hj => H j (by omega))
    omega

lemma crit_below {r A B C D : ℝ} (hB : 0 < B) (hD : 0 < D) (hpos : A + C < r * (B + D))
    (h1 : (r * (B + D) - (A + C)) * B < (r * B - A) * (B + D))
    (h2 : (r * (B + D) - (A + C)) * D < (C - r * D) * (B + D)) :
    |r - (A + C) / (B + D)| < r - A / B ∧ |r - (A + C) / (B + D)| < C / D - r := by
  have hBD : 0 < B + D := by linarith
  have e0 : r - (A + C) / (B + D) = (r * (B + D) - (A + C)) / (B + D) := by
    field_simp
  have e1 : r - A / B = (r * B - A) / B := by field_simp
  have e2 : C / D - r = (C - r * D) / D := by field_simp
  rw [e0, e1, e2, abs_of_pos (div_pos (by linarith) hBD)]
  constructor
  · rw [div_lt_div_iff₀ hBD hB]; linarith
  · rw [div_lt_div_iff₀ hBD hD]; linarith

lemma crit_above {r A B C D : ℝ} (hB : 0 < B) (hD : 0 < D) (hpos : r * (B + D) < A + C)
    (h1 : ((A + C) - r * (B + D)) * B < (r * B - A) * (B + D))
    (h2 : ((A + C) - r * (B + D)) * D < (C - r * D) * (B + D)) :
    |r - (A + C) / (B + D)| < r - A / B ∧ |r - (A + C) / (B + D)| < C / D - r := by
  have hBD : 0 < B + D := by linarith
  have e0 : (A + C) / (B + D) - r = ((A + C) - r * (B + D)) / (B + D) := by
    field_simp
  have e1 : r - A / B = (r * B - A) / B := by field_simp
  have e2 : C / D - r = (C - r * D) / D := by field_simp
  rw [abs_sub_comm, e0, e1, e2, abs_of_pos (div_pos (by linarith) hBD)]
  constructor
  · rw [div_lt_div_iff₀ hBD hB]; linarith
  · rw [div_lt_div_iff₀ hBD hD]; linarith

lemma runL {r : ℝ} (hr : Irrational r) (t a b c d : ℕ) (hs : sb r t = ⟨a, b, c, d⟩)
    (hg : Good r ⟨a, b, c, d⟩) (hL : (a : ℝ) + c < r * ((b : ℝ) + d)) :
    ∃ ℓ, 1 ≤ ℓ ∧ cnt r t + (ℓ + 1) / 2 ≤ cnt r (t + ℓ) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have g2' : (a : ℝ) < r * b := g2
  have g3' : r * d < (c : ℝ) := g3
  have g4' : 0 < b := g4
  have g5' : 0 < d := g5
  have hb : (0 : ℝ) < b := by exact_mod_cast g4'
  have hd : (0 : ℝ) < d := by exact_mod_cast g5'
  have hV : 0 < (c : ℝ) - r * d := by linarith
  have hU : 0 < r * (b : ℝ) - a := by linarith
  have hVU : (c : ℝ) - r * d < r * b - a := by linarith
  set J := ⌊(r * (b : ℝ) - a) / ((c : ℝ) - r * d)⌋₊ with hJdef
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hV]; linarith)
  have hJle : (J : ℝ) * ((c : ℝ) - r * d) ≤ r * b - a := by
    have := Nat.floor_le (div_nonneg hU.le hV.le)
    rwa [← hJdef, le_div_iff₀ hV] at this
  have hJlt : r * (b : ℝ) - a < ((J : ℝ) + 1) * ((c : ℝ) - r * d) := by
    have := Nat.lt_floor_add_one ((r * (b : ℝ) - a) / ((c : ℝ) - r * d))
    rwa [← hJdef, div_lt_iff₀ hV] at this
  have hstrict : ∀ i, i ≤ J → (i : ℝ) * ((c : ℝ) - r * d) < r * b - a := by
    intro i hi
    have h1 : (i : ℝ) * ((c : ℝ) - r * d) ≤ r * b - a :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hV.le) hJle
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hpos : 0 < b + i * d := Nat.lt_of_lt_of_le g4' (Nat.le_add_right _ _)
      apply irr_ne hr hpos (a + i * c)
      push_cast
      linear_combination -h
  have hit : ∀ j, j ≤ J → sb r (t + j) = ⟨a + j * c, b + j * d, c, d⟩ := by
    intro j
    induction j with
    | zero => intro _; simpa using hs
    | succ j ih =>
      intro hj
      show step r (sb r (t + j)) = _
      rw [ih (by omega)]
      unfold step
      rw [if_pos]
      · show (⟨a + j * c + c, b + j * d + d, c, d⟩ : St) = ⟨a + (j + 1) * c, b + (j + 1) * d, c, d⟩
        congr 1 <;> ring
      · show ((a + j * c : ℕ) : ℝ) + c < r * (((b + j * d : ℕ) : ℝ) + d)
        have := hstrict (j + 1) hj
        push_cast at this ⊢
        linarith
  have hdrop : ∀ j, J / 2 ≤ j → j < J → drop r (sb r (t + j)) := by
    intro j hj1 hj2
    rw [hit j hj2.le]
    have hs1 := hstrict (j + 1) (by omega)
    have hi : ((J : ℝ) + 1) ≤ 2 * ((j : ℝ) + 1) := by
      exact_mod_cast (show J + 1 ≤ 2 * (j + 1) by omega)
    have hpos : 0 < b + j * d := Nat.lt_of_lt_of_le g4' (Nat.le_add_right _ _)
    have hB : (0 : ℝ) < ((b + j * d : ℕ) : ℝ) := by exact_mod_cast hpos
    have hUj : 0 < r * ((b : ℝ) + j * d) - (a + j * c) := by
      push_cast at hs1
      nlinarith
    have hlt2 : r * (b : ℝ) - a < 2 * ((j : ℝ) + 1) * ((c : ℝ) - r * d) := by
      nlinarith
    refine crit_below (A := ((a + j * c : ℕ) : ℝ)) (B := ((b + j * d : ℕ) : ℝ))
      (C := c) (D := d) hB hd ?_ ?_ ?_
    · push_cast at hs1 ⊢
      nlinarith
    · push_cast
      nlinarith [mul_pos hUj hd, mul_pos hV (show (0 : ℝ) < b + j * d by push_cast at hB; exact hB)]
    · push_cast
      nlinarith [mul_pos (sub_pos.2 hlt2) hd, mul_nonneg hV.le hb.le]
  refine ⟨J, hJ1, ?_⟩
  have m1 := cnt_mono r t (J / 2)
  have m2 := cnt_run r (t + J / 2) (J - J / 2) (fun j hj => by
    have := hdrop (J / 2 + j) (by omega) (by omega)
    rwa [← add_assoc] at this)
  have e : t + J / 2 + (J - J / 2) = t + J := by omega
  rw [e] at m2
  have e2 : (J + 1) / 2 = J - J / 2 := by omega
  rw [e2]
  omega

lemma runR {r : ℝ} (hr : Irrational r) (t a b c d : ℕ) (hs : sb r t = ⟨a, b, c, d⟩)
    (hg : Good r ⟨a, b, c, d⟩) (hR : ¬ ((a : ℝ) + c < r * ((b : ℝ) + d))) :
    ∃ ℓ, 1 ≤ ℓ ∧ cnt r t + (ℓ + 1) / 2 ≤ cnt r (t + ℓ) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have g2' : (a : ℝ) < r * b := g2
  have g3' : r * d < (c : ℝ) := g3
  have g4' : 0 < b := g4
  have g5' : 0 < d := g5
  have hb : (0 : ℝ) < b := by exact_mod_cast g4'
  have hd : (0 : ℝ) < d := by exact_mod_cast g5'
  have hR' : r * ((b : ℝ) + d) < (a : ℝ) + c := by
    have hne := irr_ne hr (n := b + d) (by omega) (a + c)
    push_cast at hne
    exact lt_of_le_of_ne (not_lt.mp hR) hne
  have hV : 0 < (c : ℝ) - r * d := by linarith
  have hU : 0 < r * (b : ℝ) - a := by linarith
  have hUV : r * (b : ℝ) - a < (c : ℝ) - r * d := by linarith
  set J := ⌊((c : ℝ) - r * d) / (r * (b : ℝ) - a)⌋₊ with hJdef
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hU]; linarith)
  have hJle : (J : ℝ) * (r * (b : ℝ) - a) ≤ (c : ℝ) - r * d := by
    have := Nat.floor_le (div_nonneg hV.le hU.le)
    rwa [← hJdef, le_div_iff₀ hU] at this
  have hJlt : (c : ℝ) - r * d < ((J : ℝ) + 1) * (r * (b : ℝ) - a) := by
    have := Nat.lt_floor_add_one (((c : ℝ) - r * d) / (r * (b : ℝ) - a))
    rwa [← hJdef, div_lt_iff₀ hU] at this
  have hstrict : ∀ i, i ≤ J → (i : ℝ) * (r * (b : ℝ) - a) < (c : ℝ) - r * d := by
    intro i hi
    have h1 : (i : ℝ) * (r * (b : ℝ) - a) ≤ (c : ℝ) - r * d :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hU.le) hJle
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hpos : 0 < d + i * b := Nat.lt_of_lt_of_le g5' (Nat.le_add_right _ _)
      apply irr_ne hr hpos (c + i * a)
      push_cast
      linear_combination h
  have hit : ∀ j, j ≤ J → sb r (t + j) = ⟨a, b, c + j * a, d + j * b⟩ := by
    intro j
    induction j with
    | zero => intro _; simpa using hs
    | succ j ih =>
      intro hj
      show step r (sb r (t + j)) = _
      rw [ih (by omega)]
      unfold step
      rw [if_neg]
      · show (⟨a, b, a + (c + j * a), b + (d + j * b)⟩ : St) = ⟨a, b, c + (j + 1) * a, d + (j + 1) * b⟩
        congr 1 <;> ring
      · show ¬ ((a : ℝ) + ((c + j * a : ℕ) : ℝ) < r * ((b : ℝ) + ((d + j * b : ℕ) : ℝ)))
        have := hstrict (j + 1) hj
        push_cast at this ⊢
        intro hh
        linarith
  have hdrop : ∀ j, J / 2 ≤ j → j < J → drop r (sb r (t + j)) := by
    intro j hj1 hj2
    rw [hit j hj2.le]
    have hs1 := hstrict (j + 1) (by omega)
    have hi : ((J : ℝ) + 1) ≤ 2 * ((j : ℝ) + 1) := by
      exact_mod_cast (show J + 1 ≤ 2 * (j + 1) by omega)
    have hpos : 0 < d + j * b := Nat.lt_of_lt_of_le g5' (Nat.le_add_right _ _)
    have hD : (0 : ℝ) < ((d + j * b : ℕ) : ℝ) := by exact_mod_cast hpos
    have hVj : 0 < ((c : ℝ) + j * a) - r * ((d : ℝ) + j * b) := by
      push_cast at hs1
      nlinarith
    have hlt2 : (c : ℝ) - r * d < 2 * ((j : ℝ) + 1) * (r * (b : ℝ) - a) := by
      nlinarith
    refine crit_above (A := a) (B := b) (C := ((c + j * a : ℕ) : ℝ))
      (D := ((d + j * b : ℕ) : ℝ)) hb hD ?_ ?_ ?_
    · push_cast at hs1 ⊢
      nlinarith
    · push_cast
      nlinarith [mul_pos hU hd, mul_pos (sub_pos.2 hlt2) hb]
    · push_cast
      nlinarith [mul_pos hVj hb, mul_pos hU (show (0 : ℝ) < d + j * b by push_cast at hD; exact hD)]
  refine ⟨J, hJ1, ?_⟩
  have m1 := cnt_mono r t (J / 2)
  have m2 := cnt_run r (t + J / 2) (J - J / 2) (fun j hj => by
    have := hdrop (J / 2 + j) (by omega) (by omega)
    rwa [← add_assoc] at this)
  have e : t + J / 2 + (J - J / 2) = t + J := by omega
  rw [e] at m2
  have e2 : (J + 1) / 2 = J - J / 2 := by omega
  rw [e2]
  omega

lemma window {r : ℝ} (hr : Irrational r) (h0 : 0 < r) (h1 : r < 1) (t : ℕ) :
    ∃ ℓ, 1 ≤ ℓ ∧ cnt r t + (ℓ + 1) / 2 ≤ cnt r (t + ℓ) := by
  have hg0 := sb_good hr h0 h1 t
  rcases h : sb r t with ⟨a, b, c, d⟩
  rw [h] at hg0
  by_cases hL : (a : ℝ) + c < r * ((b : ℝ) + d)
  · exact runL hr t a b c d h hg0 hL
  · exact runR hr t a b c d h hg0 hL

lemma goodtimes {r : ℝ} (hr : Irrational r) (h0 : 0 < r) (h1 : r < 1) :
    ∀ N, ∃ t, N ≤ cnt r t ∧ t ≤ 2 * cnt r t
  | 0 => ⟨0, Nat.zero_le _, Nat.zero_le _⟩
  | N+1 => by
    obtain ⟨t, ht1, ht2⟩ := goodtimes hr h0 h1 N
    obtain ⟨ℓ, hl1, hl2⟩ := window hr h0 h1 t
    exact ⟨t + ℓ, by omega, by omega⟩

end P393373

open P393373 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393373.main) := by
  intro H
  obtain ⟨r, hr01, hirr, N, hN⟩ := H (fun k => 4 ^ k + 1)
  have h0 : 0 < r := lt_of_le_of_ne hr01.1 (Ne.symm hirr.ne_zero)
  have h1 : r < 1 := lt_of_le_of_ne hr01.2 hirr.ne_one
  obtain ⟨t, hNt, ht⟩ := goodtimes hirr h0 h1 N
  have hA : 4 ^ cnt r t + 1 ≤ OMA.S_mo_393373.appr r (cnt r t) := hN _ hNt
  have hB := (chain hirr h0 h1 t).2
  have hC := max_sb r t
  have hD : 2 ^ t ≤ 4 ^ cnt r t := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) ht
  exact absurd (hA.trans (hB.trans (hC.trans hD))) (Nat.not_succ_le_self _)
