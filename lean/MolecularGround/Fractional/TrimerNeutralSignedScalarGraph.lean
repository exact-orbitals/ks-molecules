module

public import MolecularGround.Fractional.TrimerNeutralLineLaplacian
public import MolecularGround.Analysis.LocalElliptic

/-! Sign-normalized scalar graph error against the actual neutral member. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.LocalizedGap

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)

/-- The fixed-spin component of a real normalized trial is close to a signed
actual ground component in the full configuration graph norm. -/
theorem residual_signed_scalar_graph (hD : 384 * G.R ≤ D) (hRadial : G.Radial)
    (P : G.BlockLabels g H hD) {s : State g.molecule 3} (hs : g.IsNeutralMember s)
    (hsE : |s.energy| ≤ 2)
    {E δ : ℝ} (hδ : 0 < δ) (hGap : δ ≤ G.level - E) (hE : |E| ≤ 2)
    {u : Config 3 → ℂ} (hu : IsTest u) (hUr : ∀ᵐ x, (u x).im = 0)
    {U R : HeatSpace} (hU : U =ᵐ[volume] u)
    (hR : R =ᵐ[volume] g.molecule.shifted E u (Δ u))
    (hMass : ‖U‖ ^ 2 = 1 / 3)
    (hm : (Motion.mirror g).pull U = U)
    (hp : (Motion.electrons g.molecule Central.swap).pull U = -U) :
    ∃ b : ℝ, (b = 1 ∨ b = -1) ∧
      (eLpNorm (u - fun x => b • s.ψ evenSpinTag x) 2 volume).toReal +
        (eLpNorm (Δ u - fun x => b • ((2 * (g.molecule.coulombEnergy x - s.energy)) •
          s.ψ evenSpinTag x)) 2 volume).toReal ≤
      20002 * (20001 / δ + 20000) * ‖R‖ := by
  let V := physicalEvenComponent s
  let v := s.ψ evenSpinTag
  let lv := fun x => (2 * (g.molecule.coulombEnergy x - s.energy)) • v x
  have hv : HasH2Laplacian v (s.grad evenSpinTag) lv :=
    (s.hasH1Gradient evenSpinTag).hasH2Laplacian_of_equation fun _ hη =>
      s.equation hs.1.2.le hs.1.excess_eq_zero evenSpinTag hη
  have hV : V =ᵐ[volume] v := (s.hasH1Gradient evenSpinTag).memLp.coeFn_toLp
  have hVr : ∀ᵐ x, (V x).im = 0 := by
    filter_upwards [hV,hs.2.1 evenSpinTag] with x h₁ h₂
    rw [h₁]
    exact h₂
  have hUr' : ∀ᵐ x, (U x).im = 0 := by
    filter_upwards [hU,hUr] with x h₁ h₂
    rw [h₁]
    exact h₂
  have hVmass : ‖V‖ ^ 2 = 1 / 3 := physicalEvenComponent_norm_sq hs
  have hV₀ : V ≠ 0 := by intro hz; rw [hz,norm_zero] at hVmass; norm_num at hVmass
  have heq : ‖U‖ = ‖V‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
      (hMass.trans hVmass.symm)
  have hL : g.molecule.shifted s.energy v lv = 0 := by
    funext x
    change -(1 / 2 : ℝ) • ((2 * (g.molecule.coulombEnergy x - s.energy)) • v x) +
      (g.molecule.coulombEnergy x - s.energy) • v x = 0
    rw [smul_smul, show -(1 / 2 : ℝ) * (2 * (g.molecule.coulombEnergy x - s.energy)) =
      -(g.molecule.coulombEnergy x - s.energy) by ring, neg_smul, neg_add_cancel]
  have hGraph := EquilateralTrimer.uniform_laplacian_graph g hsE hv
  rw [hL,eLpNorm_zero,ENNReal.toReal_zero,add_zero,← eLpNorm_congr_ae hV,← Lp.norm_def] at hGraph
  obtain ⟨a,W,dw,lw,hDec,hOrth,hw,hW⟩ := G.residual_physical_line_graph g H hD hRadial P hs
    hδ hGap hE hu.hasH2Laplacian_of_compact hU hR hm hp
  have hVm : V ∈ G.block g H := by
    obtain ⟨x,hx,_,_⟩ := G.physicalEvenComponent_line_of_labels g H hD P hs
    change physicalEvenComponent s ∈ G.block g H
    rw [← hx]
    exact x.property
  obtain ⟨b,hb,heB⟩ := line_graph_sign hu.hasH2Laplacian_of_compact hv hw hU hV hUr' hVr
    hV₀ heq hDec (hOrth _ hVm) (by norm_num : (0 : ℝ) ≤ 20000) hGraph
  have hUb : U - (b : ℂ) • V =ᵐ[volume] u - fun x => b • v x := by
    filter_upwards [Lp.coeFn_sub U ((b : ℂ) • V), Lp.coeFn_smul (b : ℂ) V, hU,hV] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply,h₂,Pi.smul_apply,h₃,h₄]
    rfl
  rw [Lp.norm_def, eLpNorm_congr_ae hUb] at heB
  rw [show (2 : ℝ) + 20000 = 20002 by norm_num] at heB
  refine ⟨b,hb,heB.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hW (by norm_num)

end MolecularGround.Fractional.Trimer.LocalizedGap
