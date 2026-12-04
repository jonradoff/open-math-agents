import OMAStatements.S_mo_363302

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_363302.main := by
  intro G V _ _ _ _ _ K hK P hP e h0 hpow hdecomp K1 hK1 hKK1 g hg
  obtain ⟨p, hgkv⟩ := hdecomp g
  have hk1 : ((p.1 : K) : G) ∈ K1 := hKK1 p.1.2
  have hev : ((e p.2 : P) : G) ∈ K1 := by
    have hrw : ((e p.2 : P) : G) = ((p.1 : K) : G)⁻¹ * g := by rw [hgkv, inv_mul_cancel_left]
    rw [hrw]
    exact K1.mul_mem (K1.inv_mem hk1) hg
  have hcomp : IsCompact (e ⁻¹' ((Subtype.val : P → G) ⁻¹' (K1 : Set G))) := by
    rw [e.isCompact_preimage]
    exact hP.isClosedEmbedding_subtypeVal.isCompact_preimage hK1
  obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
  have hn : ∀ n : ℕ, (n : ℝ) * ‖p.2‖ ≤ R := by
    intro n
    have hmem : n • p.2 ∈ e ⁻¹' ((Subtype.val : P → G) ⁻¹' (K1 : Set G)) := by
      simp only [mem_preimage, SetLike.mem_coe]
      rw [hpow]
      exact K1.pow_mem hev n
    have hle := hR _ hmem
    rwa [RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul] at hle
  have hv : p.2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 hne
    obtain ⟨n, hnR⟩ := exists_nat_gt (R / ‖p.2‖)
    have hle := hn n
    rw [div_lt_iff₀ hpos] at hnR
    linarith
  have hgk : g = ((p.1 : K) : G) := by rw [hgkv, hv, h0, mul_one]
  rw [hgk]
  exact p.1.2
