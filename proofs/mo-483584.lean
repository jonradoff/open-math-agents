import OMAStatements.S_mo_483584

/-!
Pólya's orchard with trees at the Gaussian primes (MathOverflow 483584).

A ray of slope `t` in `[0, 1]` meets the closed disk of radius `r` at `(a, b)` exactly when
`(a t - b)^2 ≤ r^2 (1 + t^2)`. For `a^2 ≥ r^2` this is a convex quadratic inequality in `t`, so a disk
that blocks two slopes blocks every slope between them (`piece`).

Sufficiency: for each range of `R^2` a cover of `[0, 1]` by at most six trees, with rational breakpoints,
at the critical radius (`cover1` to `cover5`).

Necessity: a slope that escapes every tree in the range (`0`, `1/5`, `1/7`, `1/9`, `1/3`). The first four
are finite checks; for `1/3` a tree with `a = 3 b` would have norm `10 b^2`, never prime (`esc5`).
-/

namespace OMA.Sol483584

open OMA.S_mo_483584

/-- Convexity in the slope: blocking at `s` and at `e` gives blocking on `[s, e]`. -/
lemma piece {a b c s e t : ℝ} (hc : c ≤ a ^ 2) (hs : (a * s - b) ^ 2 ≤ c * (1 + s ^ 2))
    (he : (a * e - b) ^ 2 ≤ c * (1 + e ^ 2)) (h1 : s ≤ t) (h2 : t ≤ e) :
    (a * t - b) ^ 2 ≤ c * (1 + t ^ 2) := by
  have key : (e - s) * ((a * t - b) ^ 2 - c * (1 + t ^ 2)) =
      (e - t) * ((a * s - b) ^ 2 - c * (1 + s ^ 2)) + (t - s) * ((a * e - b) ^ 2 - c * (1 + e ^ 2))
        - (a ^ 2 - c) * (t - s) * (e - t) * (e - s) := by ring
  have h3 : (e - t) * ((a * s - b) ^ 2 - c * (1 + s ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h4 : (t - s) * ((a * e - b) ^ 2 - c * (1 + e ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h5 : 0 ≤ (a ^ 2 - c) * (t - s) * (e - t) * (e - s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have hts : t = s := le_antisymm (by linarith) h1
    rw [hts]
    exact hs
  · by_contra hX
    replace hX := not_le.mp hX
    have : 0 < (e - s) * ((a * t - b) ^ 2 - c * (1 + t ^ 2)) := mul_pos (by linarith) (by linarith)
    linarith

/-- `piece` for a tree with natural coordinates. -/
lemma pieceN {a b : ℕ} {c s e t : ℝ} (hc : c ≤ (a : ℝ) ^ 2)
    (hs : ((a : ℝ) * s - b) ^ 2 ≤ c * (1 + s ^ 2)) (he : ((a : ℝ) * e - b) ^ 2 ≤ c * (1 + e ^ 2))
    (h1 : s ≤ t) (h2 : t ≤ e) : ((a : ℝ) * t - b) ^ 2 ≤ c * (1 + t ^ 2) :=
  piece hc hs he h1 h2

lemma tree11 : tree 1 1 := ⟨le_rfl, Or.inl (by norm_num)⟩
lemma tree21 : tree 2 1 := ⟨by norm_num, Or.inl (by norm_num)⟩
lemma tree30 : tree 3 0 := ⟨by norm_num, Or.inr ⟨rfl, by norm_num, by norm_num⟩⟩
lemma tree41 : tree 4 1 := ⟨by norm_num, Or.inl (by norm_num)⟩
lemma tree61 : tree 6 1 := ⟨by norm_num, Or.inl (by norm_num)⟩
lemma tree101 : tree 10 1 := ⟨by norm_num, Or.inl (by norm_num)⟩

/-- A cover at squared radius `c` by trees of norm at most `N` blocks every `R ≥ √N`, `r^2 ≥ c`. -/
lemma blocked_of_cover {R r N c : ℝ} (hN : N ≤ R ^ 2) (hc : c ≤ r ^ 2)
    (hcov : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ a b : ℕ, tree a b ∧ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ N ∧
      ((a : ℝ) * t - b) ^ 2 ≤ c * (1 + t ^ 2)) : blocked R r := by
  intro t h0 h1
  obtain ⟨a, b, ht, hn, hq⟩ := hcov t h0 h1
  exact ⟨a, b, ht, hn.trans hN, hq.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

/-- An escaping slope: if every tree within `R` misses the slope `t` at squared radius below `c`,
then blocking needs `r^2 ≥ c`. -/
lemma le_of_blocked {R r t c : ℝ} (hb : blocked R r) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hesc : ∀ a b : ℕ, tree a b → (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ R ^ 2 →
      c * (1 + t ^ 2) ≤ ((a : ℝ) * t - b) ^ 2) : c ≤ r ^ 2 := by
  obtain ⟨a, b, ht, hn, hq⟩ := hb t h0 h1
  have h := (hesc a b ht hn).trans hq
  exact le_of_mul_le_mul_right h (by positivity)

/-! ### The five covers -/

lemma cover1 (t : ℝ) (h0 : 0 ≤ t) (_h1 : t ≤ 1) : ∃ a b : ℕ, tree a b ∧
    (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 2 ∧ ((a : ℝ) * t - b) ^ 2 ≤ 1 * (1 + t ^ 2) :=
  ⟨1, 1, tree11, by norm_num, by push_cast; nlinarith⟩

lemma cover2 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ a b : ℕ, tree a b ∧
    (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 9 ∧ ((a : ℝ) * t - b) ^ 2 ≤ 9 / 26 * (1 + t ^ 2) := by
  rcases le_total t (1 / 5) with h | h
  · exact ⟨3, 0, tree30, by norm_num,
      pieceN (s := 0) (e := 1 / 5) (by norm_num) (by norm_num) (by norm_num) h0 h⟩
  rcases le_total t (1 / 2) with h' | h'
  · exact ⟨2, 1, tree21, by norm_num,
      pieceN (s := 1 / 5) (e := 1 / 2) (by norm_num) (by norm_num) (by norm_num) h h'⟩
  · exact ⟨1, 1, tree11, by norm_num,
      pieceN (s := 1 / 2) (e := 1) (by norm_num) (by norm_num) (by norm_num) h' h1⟩

lemma cover3 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ a b : ℕ, tree a b ∧
    (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 17 ∧ ((a : ℝ) * t - b) ^ 2 ≤ 9 / 50 * (1 + t ^ 2) := by
  rcases le_total t (1 / 7) with h | h
  · exact ⟨3, 0, tree30, by norm_num,
      pieceN (s := 0) (e := 1 / 7) (by norm_num) (by norm_num) (by norm_num) h0 h⟩
  rcases le_total t (1 / 3) with h' | h'
  · exact ⟨4, 1, tree41, by norm_num,
      pieceN (s := 1 / 7) (e := 1 / 3) (by norm_num) (by norm_num) (by norm_num) h h'⟩
  rcases le_total t (2 / 3) with h'' | h''
  · exact ⟨2, 1, tree21, by norm_num,
      pieceN (s := 1 / 3) (e := 2 / 3) (by norm_num) (by norm_num) (by norm_num) h' h''⟩
  · exact ⟨1, 1, tree11, by norm_num,
      pieceN (s := 2 / 3) (e := 1) (by norm_num) (by norm_num) (by norm_num) h'' h1⟩

lemma cover4 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ a b : ℕ, tree a b ∧
    (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 37 ∧ ((a : ℝ) * t - b) ^ 2 ≤ 9 / 82 * (1 + t ^ 2) := by
  rcases le_total t (1 / 9) with h | h
  · exact ⟨3, 0, tree30, by norm_num,
      pieceN (s := 0) (e := 1 / 9) (by norm_num) (by norm_num) (by norm_num) h0 h⟩
  rcases le_total t (1 / 5) with h' | h'
  · exact ⟨6, 1, tree61, by norm_num,
      pieceN (s := 1 / 9) (e := 1 / 5) (by norm_num) (by norm_num) (by norm_num) h h'⟩
  rcases le_total t (1 / 3) with h'' | h''
  · exact ⟨4, 1, tree41, by norm_num,
      pieceN (s := 1 / 5) (e := 1 / 3) (by norm_num) (by norm_num) (by norm_num) h' h''⟩
  rcases le_total t (2 / 3) with h''' | h'''
  · exact ⟨2, 1, tree21, by norm_num,
      pieceN (s := 1 / 3) (e := 2 / 3) (by norm_num) (by norm_num) (by norm_num) h'' h'''⟩
  · exact ⟨1, 1, tree11, by norm_num,
      pieceN (s := 2 / 3) (e := 1) (by norm_num) (by norm_num) (by norm_num) h''' h1⟩

lemma cover5 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ a b : ℕ, tree a b ∧
    (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 101 ∧ ((a : ℝ) * t - b) ^ 2 ≤ 1 / 10 * (1 + t ^ 2) := by
  rcases le_total t (1 / 10) with h | h
  · exact ⟨3, 0, tree30, by norm_num,
      pieceN (s := 0) (e := 1 / 10) (by norm_num) (by norm_num) (by norm_num) h0 h⟩
  rcases le_total t (1 / 8) with h' | h'
  · exact ⟨10, 1, tree101, by norm_num,
      pieceN (s := 1 / 10) (e := 1 / 8) (by norm_num) (by norm_num) (by norm_num) h h'⟩
  rcases le_total t (1 / 5) with h'' | h''
  · exact ⟨6, 1, tree61, by norm_num,
      pieceN (s := 1 / 8) (e := 1 / 5) (by norm_num) (by norm_num) (by norm_num) h' h''⟩
  rcases le_total t (1 / 3) with h''' | h'''
  · exact ⟨4, 1, tree41, by norm_num,
      pieceN (s := 1 / 5) (e := 1 / 3) (by norm_num) (by norm_num) (by norm_num) h'' h'''⟩
  rcases le_total t (2 / 3) with h4 | h4
  · exact ⟨2, 1, tree21, by norm_num,
      pieceN (s := 1 / 3) (e := 2 / 3) (by norm_num) (by norm_num) (by norm_num) h''' h4⟩
  · exact ⟨1, 1, tree11, by norm_num,
      pieceN (s := 2 / 3) (e := 1) (by norm_num) (by norm_num) (by norm_num) h4 h1⟩

/-! ### Escaping slopes -/

lemma tree_two_le {a b : ℕ} (h : tree a b) : 2 ≤ a ^ 2 + b ^ 2 := by
  obtain ⟨_, hp | ⟨rfl, hp, _⟩⟩ := h
  · exact hp.two_le
  · have := hp.two_le
    nlinarith

lemma esc1 {a b : ℕ} (h : tree a b) (hn : a ^ 2 + b ^ 2 < 9) : 1 ≤ b := by
  obtain ⟨hba, hp⟩ := h
  have ha : a ≤ 2 := by nlinarith
  interval_cases a <;> interval_cases b <;> revert hp hn <;> norm_num

lemma esc2 {a b : ℕ} (h : tree a b) (hn : a ^ 2 + b ^ 2 < 17) : 9 ≤ ((a : ℤ) - 5 * b) ^ 2 := by
  obtain ⟨hba, hp⟩ := h
  have ha : a ≤ 4 := by nlinarith
  interval_cases a <;> interval_cases b <;> revert hp hn <;> norm_num

lemma esc3 {a b : ℕ} (h : tree a b) (hn : a ^ 2 + b ^ 2 < 37) : 9 ≤ ((a : ℤ) - 7 * b) ^ 2 := by
  obtain ⟨hba, hp⟩ := h
  have ha : a ≤ 6 := by nlinarith
  interval_cases a <;> interval_cases b <;> revert hp hn <;> norm_num

lemma esc4 {a b : ℕ} (h : tree a b) (hn : a ^ 2 + b ^ 2 < 101) : 9 ≤ ((a : ℤ) - 9 * b) ^ 2 := by
  obtain ⟨hba, hp⟩ := h
  have ha : a ≤ 10 := by nlinarith
  interval_cases a <;> interval_cases b <;> revert hp hn <;> norm_num

/-- The slope `1/3` escapes every Gaussian-prime tree: `a = 3 b` would give norm `10 b^2`. -/
lemma esc5 {a b : ℕ} (h : tree a b) : 1 ≤ ((a : ℤ) - 3 * b) ^ 2 := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hz : (a : ℤ) - 3 * b = 0 := by
    have h1 : |(a : ℤ) - 3 * b| < 1 := (sq_lt_one_iff_abs_lt_one _).mp hlt
    exact Int.abs_lt_one_iff.mp h1
  have hab : a = 3 * b := by omega
  subst hab
  obtain ⟨_, hp | ⟨rfl, hp, _⟩⟩ := h
  · have h2 : 2 ∣ (3 * b) ^ 2 + b ^ 2 := ⟨5 * b ^ 2, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
    · norm_num at h
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · norm_num at h
      · nlinarith
  · norm_num at hp

lemma norm_lt {a b : ℕ} {R : ℝ} {N : ℕ} (hn : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ R ^ 2) (hR : R ^ 2 < N) :
    a ^ 2 + b ^ 2 < N := by
  have : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 < N := lt_of_le_of_lt hn hR
  exact_mod_cast this

end OMA.Sol483584

open OMA.S_mo_483584 OMA.Sol483584 in
theorem OMA.solution : type_of% @OMA.S_mo_483584.main := by
  intro R r _ _
  constructor
  · intro hb
    have h2 : (2 : ℝ) ≤ R ^ 2 := by
      obtain ⟨a, b, ht, hn, _⟩ := hb 0 le_rfl zero_le_one
      have h := tree_two_le ht
      have h' : (2 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast h
      linarith
    refine ⟨h2, ?_⟩
    unfold criticalSq
    split_ifs with h9 h17 h37 h101
    · refine le_of_blocked hb (t := 0) le_rfl zero_le_one ?_
      intro a b ht hn
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast esc1 ht (norm_lt (N := 9) hn (by exact_mod_cast h9))
      nlinarith
    · refine le_of_blocked hb (t := 1 / 5) (by norm_num) (by norm_num) ?_
      intro a b ht hn
      have h' : (9 : ℝ) ≤ ((a : ℝ) - 5 * b) ^ 2 := by
        exact_mod_cast esc2 ht (norm_lt (N := 17) hn (by exact_mod_cast h17))
      nlinarith
    · refine le_of_blocked hb (t := 1 / 7) (by norm_num) (by norm_num) ?_
      intro a b ht hn
      have h' : (9 : ℝ) ≤ ((a : ℝ) - 7 * b) ^ 2 := by
        exact_mod_cast esc3 ht (norm_lt (N := 37) hn (by exact_mod_cast h37))
      nlinarith
    · refine le_of_blocked hb (t := 1 / 9) (by norm_num) (by norm_num) ?_
      intro a b ht hn
      have h' : (9 : ℝ) ≤ ((a : ℝ) - 9 * b) ^ 2 := by
        exact_mod_cast esc4 ht (norm_lt (N := 101) hn (by exact_mod_cast h101))
      nlinarith
    · refine le_of_blocked hb (t := 1 / 3) (by norm_num) (by norm_num) ?_
      intro a b ht _
      have h' : (1 : ℝ) ≤ ((a : ℝ) - 3 * b) ^ 2 := by exact_mod_cast esc5 ht
      nlinarith
  · rintro ⟨h2, hc⟩
    unfold criticalSq at hc
    split_ifs at hc with h9 h17 h37 h101
    · exact blocked_of_cover h2 hc cover1
    · exact blocked_of_cover (by linarith [not_lt.mp h9]) hc cover2
    · exact blocked_of_cover (by linarith [not_lt.mp h17]) hc cover3
    · exact blocked_of_cover (by linarith [not_lt.mp h37]) hc cover4
    · exact blocked_of_cover (by linarith [not_lt.mp h101]) hc cover5
