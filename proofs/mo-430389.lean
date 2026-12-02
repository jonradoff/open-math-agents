import OMAStatements.S_mo_430389

namespace OMA.P_mo_430389

open Filter Topology

/-- Points `(x, e)` where the tail of `u · x` from `k` on is `e/2`-Cauchy, or `e = 0`. -/
def Fk (u : ℕ → OMA.S_mo_430389.I → OMA.S_mo_430389.I) (k : ℕ) :
    Set (OMA.S_mo_430389.I × OMA.S_mo_430389.I) :=
  {p | ∀ i j : ℕ, dist (u (i + k) p.1) (u (j + k) p.1) ≤ p.2.val / 2} ∪ {p | p.2.val = 0}

theorem Fk_closed (u : ℕ → OMA.S_mo_430389.I → OMA.S_mo_430389.I) (hu : ∀ n, Continuous (u n))
    (k : ℕ) : IsClosed (Fk u k) := by
  unfold Fk
  apply IsClosed.union
  · have hset : {p : OMA.S_mo_430389.I × OMA.S_mo_430389.I |
          ∀ i j : ℕ, dist (u (i + k) p.1) (u (j + k) p.1) ≤ p.2.val / 2}
        = ⋂ i : ℕ, ⋂ j : ℕ, {p | dist (u (i + k) p.1) (u (j + k) p.1) ≤ p.2.val / 2} := by
      ext p
      simp only [Set.mem_iInter]
      rfl
    rw [hset]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_le (((hu _).comp continuous_fst).dist ((hu _).comp continuous_fst))
      ((continuous_subtype_val.comp continuous_snd).div_const 2)
  · exact isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const

theorem Fk_mono (u : ℕ → OMA.S_mo_430389.I → OMA.S_mo_430389.I) (k k' : ℕ) (hkk : k ≤ k')
    (p : OMA.S_mo_430389.I × OMA.S_mo_430389.I) (hp : p ∈ Fk u k) : p ∈ Fk u k' := by
  unfold Fk at hp ⊢
  rw [Set.mem_union] at hp ⊢
  rcases hp with hp | hp
  · left
    intro i j
    have h := hp (i + (k' - k)) (j + (k' - k))
    rwa [show i + (k' - k) + k = i + k' by omega, show j + (k' - k) + k = j + k' by omega] at h
  · right
    exact hp

theorem Fk_cover (u : ℕ → OMA.S_mo_430389.I → OMA.S_mo_430389.I)
    (f : OMA.S_mo_430389.I → OMA.S_mo_430389.I)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (p : OMA.S_mo_430389.I × OMA.S_mo_430389.I) : ∃ k, p ∈ Fk u k := by
  unfold Fk
  by_cases h0 : p.2.val = 0
  · exact ⟨0, Set.mem_union_right _ h0⟩
  · have hpos : 0 < p.2.val / 4 := by
      have h1 : 0 ≤ p.2.val := p.2.2.1
      have h2 : 0 < p.2.val := lt_of_le_of_ne h1 (Ne.symm h0)
      positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlim p.1) _ hpos
    refine ⟨N, Set.mem_union_left _ (fun i j => ?_)⟩
    have h1 := hN (i + N) (by omega)
    have h2 := hN (j + N) (by omega)
    calc dist (u (i + N) p.1) (u (j + N) p.1)
        ≤ dist (u (i + N) p.1) (f p.1) + dist (u (j + N) p.1) (f p.1) := dist_triangle_right _ _ _
      _ ≤ p.2.val / 2 := by linarith

theorem tail_bound (u : ℕ → OMA.S_mo_430389.I → OMA.S_mo_430389.I)
    (f : OMA.S_mo_430389.I → OMA.S_mo_430389.I)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (x ε : OMA.S_mo_430389.I) (hε : 0 < ε.val) (k m : ℕ) (hk : (x, ε) ∈ Fk u k) (hm : k ≤ m) :
    dist (u m x) (f x) < ε.val := by
  unfold Fk at hk
  rw [Set.mem_union] at hk
  rcases hk with hk | hk
  · have hT : Tendsto (fun j => u (j + k) x) atTop (𝓝 (f x)) :=
      (tendsto_add_atTop_iff_nat _).2 (hlim x)
    have hle : dist (u m x) (f x) ≤ ε.val / 2 := by
      refine le_of_tendsto' (tendsto_const_nhds.dist hT) (fun j => ?_)
      have h := hk (m - k) j
      rw [Nat.sub_add_cancel hm] at h
      exact h
    linarith
  · exact absurd hk (ne_of_gt hε)

end OMA.P_mo_430389

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_430389.main := by
  intro u f hu hlim
  classical
  refine ⟨fun p => Nat.find (OMA.P_mo_430389.Fk_cover u f hlim p), ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro k
    have hset : (fun p => Nat.find (OMA.P_mo_430389.Fk_cover u f hlim p)) ⁻¹' Set.Iic k
        = OMA.P_mo_430389.Fk u k := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Iic, Nat.find_le_iff]
      constructor
      · rintro ⟨m, hm, hp⟩
        exact OMA.P_mo_430389.Fk_mono u m k hm p hp
      · intro hp
        exact ⟨k, le_rfl, hp⟩
    rw [hset]
    exact OMA.P_mo_430389.Fk_closed u hu k
  · intro x ε hε m hm
    exact OMA.P_mo_430389.tail_bound u f hlim x ε hε _ m
      (Nat.find_spec (OMA.P_mo_430389.Fk_cover u f hlim (x, ε))) hm
