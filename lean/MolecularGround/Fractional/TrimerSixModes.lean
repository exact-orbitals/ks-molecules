module

public import MolecularGround.Fractional.TrimerSpectralCount
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Strong eigenstates in the six-dimensional labelled-electron cluster. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

namespace LocalizedGap

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)

theorem eigenmode (v : G.block g H) (hv : ‖v‖ = 1) (r : ℝ)
    (he : H.B v = (r : ℂ) • (v : HeatSpace)) :
    r⁻¹ - H.c < G.level ∧
    ∃ du l, HasH2Laplacian (v : HeatSpace) du l ∧
      g.molecule.shifted (r⁻¹ - H.c) (v : HeatSpace) l =ᵐ[volume] 0 := by
  let V : HeatSpace := v
  have hn : ‖V‖ = 1 := hv
  have hv' : V ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have hr : r ≠ 0 := by
    intro h
    apply hv'
    apply H.injective
    change H.B v = _
    rw [he,h,Complex.ofReal_zero,zero_smul,map_zero]
  let x := (↑(r⁻¹) : ℂ) • V
  have hB : H.B x = V := by
    change H.B ((↑(r⁻¹) : ℂ) • (v : HeatSpace)) = _
    rw [map_smul,he,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hr,Complex.ofReal_one,one_smul]
  have hx : x ∈ G.block g H := (G.block g H).smul_mem _ v.property
  have hne : x ≠ 0 := fun h => hv' (hB.symm.trans (by rw [h,map_zero]))
  have hp := LowSpectrum.polynomial_pos H.B (H.c + G.level) H.positive hx hne
  rw [LowSpectrum.polynomial_value _ _ H.positive,hB,hn] at hp
  have hi : (⟪x,V⟫_ℂ).re = r⁻¹ := by
    unfold x
    rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,hn]
    simp
  constructor
  · rw [hi] at hp
    linarith
  obtain ⟨du,l,hu,hl⟩ := H.solves x
  rw [hB] at hu hl
  refine ⟨du,l,hu,?_⟩
  have hae : x =ᵐ[volume] fun y => r⁻¹ • V y := by
    have h : x = r⁻¹ • V := (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
    rw [h]
    exact Lp.coeFn_smul _ _
  filter_upwards [hae] with y hy
  have h := (hl y).trans hy
  change g.molecule.shifted (r⁻¹-H.c) V l y = 0
  unfold Molecule.shifted at *
  rw [show g.molecule.coulombEnergy y - (r⁻¹ - H.c) =
    (g.molecule.coulombEnergy y - -H.c) - r⁻¹ by ring,sub_smul,← add_sub_assoc,h,sub_self]

/-- An orthonormal eigenbasis for the invariant subspace. The indices
describe basis order alone, with no assigned permutation types. -/
theorem exists_block_basis (hD : 384*G.R ≤ D) :
    ∃ b : OrthonormalBasis (Fin 6) ℂ (G.block g H), ∃ r : Fin 6 → ℝ,
      ∀ i, H.B (b i) = (r i : ℂ) • (b i : HeatSpace) := by
  have := G.block_finite g H hD
  have hs := G.block_symmetric g H
  have hn := G.block_count g H hD
  refine ⟨hs.eigenvectorBasis hn,hs.eigenvalues hn,fun i => ?_⟩
  exact congrArg Subtype.val (hs.apply_eigenvectorBasis hn i)

include H in
theorem exists_six_modes (hD : 384*G.R ≤ D) :
    Nonempty (LowModes g.molecule G.level (Fin 6)) := by
  obtain ⟨b,r,hr⟩ := G.exists_block_basis g H hD
  have hn := b.orthonormal
  have he i := G.eigenmode g H (b i) (hn.1 i) (r i) (hr i)
  choose du l h using (fun i => (he i).2)
  have hi (i j : Fin 6) :
      (∫ x, ⟪(b i : HeatSpace) x,(b j : HeatSpace) x⟫_ℂ) = if i = j then 1 else 0 := by
    rw [← L2.inner_def]
    exact orthonormal_iff_ite.mp hn i j
  exact ⟨⟨fun i => (b i : HeatSpace),du,l,fun i => (r i)⁻¹ - H.c,fun i => (h i).1,
    fun i => (h i).2,fun i => (hi i i).trans (ite_eq_left rfl),
    fun i j hij => (hi i j).trans (ite_eq_right hij),fun i => (he i).1⟩⟩

/-- No external resolvent data or mode existence premise is needed. -/
theorem six_modes (hD : 384*G.R ≤ D) :
    Nonempty (LowModes g.molecule G.level (Fin 6)) := by
  obtain ⟨H⟩ := exists_heatResolvent g.molecule
  exact G.exists_six_modes g H hD

/-- Every orthonormal sextuple strictly below the threshold has the
full complementary form gap. This works in any symmetry-adapted basis. -/
theorem off_modes (hD : 384*G.R ≤ D) {ι : Type} [Fintype ι] (hc : Fintype.card ι = 6)
    (P : LowModes g.molecule G.level ι)
    {w : Config 3 → ℂ} {dw : Fin 3 × Fin 3 → Config 3 → ℂ} (hw : HasH1Gradient w dw)
    (ho : ∀ i, (∫ x, ⟪P.u i x,w x⟫_ℂ) = 0) :
    G.level * (∫ x, ‖w x‖^2) ≤ energyForm g.molecule w dw := by
  let e : ι ≃ Labels := Fintype.equivOfCardEq (by simp [hc,Labels,Fintype.card_perm,Nat.factorial])
  refine P.minmax (fun i => G.trial.product g (e i)) (fun i => G.trial.product_mem g _) ?_
    w dw hw ho
  intro f df hf h
  exact G.off_products g hD hf (fun π => by simpa using h (e.symm π))

end LocalizedGap

/-- A fixed separation-independent margin isolates exactly six spatial
modes for every orientation of every sufficiently separated trimer. -/
theorem six_spatial_modes :
    ∃ L : ℝ, -3/2 < L ∧ ∀ᶠ D : ℝ in Filter.atTop, ∀ g : EquilateralTrimer D,
      ∃ P : LowModes g.molecule L (Fin 6), ∀ (f : Config 3 → ℂ)
        (df : Fin 3 × Fin 3 → Config 3 → ℂ), HasH1Gradient f df →
        (∀ i, (∫ x, ⟪P.u i x,f x⟫_ℂ) = 0) → L * (∫ x, ‖f x‖^2) ≤ energyForm g.molecule f df := by
  obtain ⟨G,-⟩ := exists_localizedGap 0
  refine ⟨G.level,G.level_gt,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (384*G.R)] with D hD g
  obtain ⟨P⟩ := G.six_modes g hD
  exact ⟨P, fun _ _ hf ho => G.off_modes g hD (Fintype.card_fin 6) P hf ho⟩

end MolecularGround.Fractional.Trimer
