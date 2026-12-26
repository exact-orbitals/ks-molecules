module

public import MolecularGround.Analysis.Launch
public import MolecularGround.Analysis.SolutionFamilies

/-!
# Level series with two root operators

At a good point of a family of formal solutions the position and the gradient of one tag span a
plane. The two null vectors of this plane are the roots of the first level series. The whole picture
can be rotated, so the axis of the plane may be any direction `n` near the first one.
-/

open Filter Topology
open scoped Gradient

@[expose] public noncomputable section

namespace MolecularGround

theorem IsSolutionFamily.exists_rootSystem {mol : Molecule} {m k : ℕ} {D e : ℝ}
    {𝒲 : Set (Config m × Config k)} {κ : Config m → Config k → ℝ} {p : Config m × Config k}
    (h : IsSolutionFamily mol D e 𝒲 κ) (hp : p ∈ 𝒲) (hk : 1 ≤ k) (hD : 0 < D) (hp2 : ‖p.2‖ = D)
    {i₀ : Fin k} (hgood : IsGoodPoint (pos p.2) (pos (∇ (κ p.1) p.2)) i₀)
    (hL : OneElectronLevels) (hR : ReducedInverse) (he : e < 0) :
    ∃ 𝒪 : Set R3, IsOpen 𝒪 ∧ 𝒪.Nonempty ∧ ∀ n ∈ 𝒪, ∃ (a a' : R3) (A : R3 → ℂ),
      ‖a‖ = 1 ∧ ‖a'‖ = 1 ∧ inner ℝ a a' = 0 ∧ inner ℝ a n = 0 ∧ inner ℝ a' n = 0 ∧
      IsBoundState mol e A ∧ A 0 = 0 ∧
      ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ J : ℕ, ∃ (d : ℕ) (L : ℕ → LevelOperator d)
        (F : ℕ → LevelSeries d) (c c' t₀ : ℂ),
        c ≠ 0 ∧ c' ≠ 0 ∧ t₀ ≠ 0 ∧ IsLevelOperator L ∧
        IsRootOperator mol (fun j => a j + s * a' j * Complex.I) c (L 1) ∧
        IsLevelSolution mol L e e J F ∧ {r | F 0 r 0 0 0 ≠ 0}.Finite ∧
        ∑ᶠ r : ℤ, t₀ ^ r • F 0 r 0 0 0 = c' • A := by
  obtain ⟨b, α, β, ρ, hα, hρ, hv, hg⟩ := exists_frame hgood.independent
  obtain ⟨O, hO, hO'⟩ := exists_turn_to (b.norm_eq_one 2)
  have h1 : ∀ᶠ n in 𝓝 (b 2), (turn (O n) p.1, turn (O n) p.2) ∈ 𝒲 :=
    ((tendsto_turn (O' := .refl ℝ R3) hO' p.1).prodMk_nhds
      (tendsto_turn (O' := .refl ℝ R3) hO' p.2)).eventually_mem (h.isOpen.mem_nhds hp)
  have h2 : ∀ᶠ n in 𝓝 (b 2), n ≠ 0 :=
    eventually_ne_nhds (norm_ne_zero_iff.1 (by rw [b.norm_eq_one]; exact one_ne_zero))
  obtain ⟨𝒪, h3, h4, h5⟩ := eventually_nhds_iff.1 (hO.and (h1.and h2))
  refine ⟨𝒪, h4, ⟨_, h5⟩, fun n hn => ?_⟩
  obtain ⟨hn1, hn2, hn0⟩ := h3 n hn
  obtain ⟨A, hA, hA0, hA'⟩ :=
    h.exists_levelSolutions hp hk hD hp2 hgood hα hρ hv hg hn2 hL hR he
  have h6 : n = ‖n‖ • b.map (O n) 2 := by
    rw [OrthonormalBasis.map_apply, hn1, smul_inv_smul₀ (norm_ne_zero_iff.2 hn0)]
  have h7 : ∀ i : Fin 3, i ≠ 2 → inner ℝ (b.map (O n) i) n = 0 := fun i hi =>
    (congrArg _ h6).trans
      (by rw [inner_smul_right, (b.map (O n)).inner_eq_zero hi, mul_zero])
  exact ⟨b.map (O n) 0, b.map (O n) 1, A, (b.map (O n)).norm_eq_one 0, (b.map (O n)).norm_eq_one 1,
    (b.map (O n)).inner_eq_zero (by decide), h7 0 (by decide), h7 1 (by decide), hA, hA0, hA'⟩

/-- **Level series with two root operators.** -/
theorem rootSystems (hL : OneElectronLevels) (hR : ReducedInverse) : RootSystems := by
  rintro mol - e he (⟨k, D, 𝒞, b, hk, hD, h𝒞, hb⟩ | ⟨m, D, d, 𝒲, -, -, hd, h𝒲, ⟨p, hp⟩, hs, h, hb⟩)
  · obtain ⟨X, hX, hXD, i₀, hgood⟩ := exists_isGoodPoint_tagExponent mol hD h𝒞 hk
    exact (hb.isSolutionFamily h𝒞 (by omega)).exists_rootSystem (p := (0, X)) hX (by omega) hD hXD
      hgood hL hR he
  · have hF := isSolutionFamily_outerPhase h𝒲 hs (fun p hp => ⟨(h p hp).2.1, (h p hp).2.2.1⟩) hb
    have hp0 := norm_ne_zero_iff.2 (config_one_ne_zero (h p hp).2.1)
    have ht : 0 < d / ‖p.2‖ := div_pos hd (norm_pos_iff.2 (norm_ne_zero_iff.1 hp0))
    have hp' : (p.1, (d / ‖p.2‖) • p.2) ∈ 𝒲 := by simpa using hs 1 _ one_pos ht p hp
    obtain ⟨-, h1, h2, h3⟩ := h _ hp'
    have h4 := (contDiffAt_outerPhase (n := 1) (config_one_ne_zero h1) h2).differentiableAt
      one_ne_zero
    refine hF.exists_rootSystem hp' le_rfl hd (by
      rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hp0]) (isGoodPoint_single
        (h1.1 0) (fun h5 => h3 ?_) (inner_gradient_outerPhase h4)) hL hR he
    ext v
    rw [← inner_gradient_left, inner_eq_sum_pos, Fin.sum_univ_one, h5, inner_zero_left]
    rfl

end MolecularGround
