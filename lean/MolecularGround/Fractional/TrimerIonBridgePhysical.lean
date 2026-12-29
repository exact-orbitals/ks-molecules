module

public import MolecularGround.Fractional.TrimerIonNormBound
public import MolecularGround.Fractional.TrimerIonNormWeak
public import MolecularGround.Fractional.TrimerIonBridgeComparison
public import MolecularGround.Fractional.TrimerIonBridgeWeight
public import MolecularGround.Fractional.TrimerNeutralBridge

/-! The physical ionic bridge estimate and its combination with neutral matching. -/

open Filter MeasureTheory Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem eventually_ionBridgeDensity :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
      (∀ i, ‖g.position i‖ ≤ D) → ∀ P : PhysicalPair g, ∀ᵐ x,
      x ∈ middleWindow g → contactSectorVectorDensity P.ion x ≤ C * hydrogenSum g x := by
  obtain ⟨M,hM,hNorm⟩ := ionRootDensity_uniform
  obtain ⟨D₁,_,hI⟩ := ionization_energy_bounds (ε := 1/2) (by norm_num)
  obtain ⟨D₂,_,hLower⟩ := low_sector_lower (ε := 1) (by norm_num)
  obtain ⟨D₃,_,hUpper⟩ := low_sector_upper (ε := 1) (by norm_num)
  let K := (M * exp 8) * (4 * exp 416)
  refine ⟨K ^ 2, sq_nonneg _, ?_⟩
  filter_upwards [eventually_ge_atTop D₁,eventually_ge_atTop D₂,eventually_ge_atTop D₃,
    eventually_ge_atTop (128:ℝ)] with D hD₁ hD₂ hD₃ hD g hg P
  have hD0 : 0 < D := by linarith
  obtain ⟨E,hE,hIon,_⟩ := hI D hD₁ g
  have h1 : (groundEnergy g.molecule 1).toReal = E 1 := by rw [← hE 1,EReal.toReal_coe]
  have h2 : P.ion.energy = E 2 := EReal.coe_eq_coe_iff.mp (P.hi.1.2.trans (hE 2).symm)
  have hthreshold : 1/2 ≤ (groundEnergy g.molecule 1).toReal - P.ion.energy := by
    rw [h1,h2]
    have h := (abs_le.mp hIon).1
    simp only [div_eq_mul_inv] at h
    linarith only [h, inv_nonneg.mpr hD0.le]
  have hEL := (hLower D hD₂ g).1
  have hEU := (hUpper D hD₃ g).1
  rw [← P.hi.1.2,EReal.coe_le_coe_iff] at hEL hEU
  have hD4 : (4:ℝ)/D ≤ 1 := (div_le_one hD0).mpr (by linarith)
  have hEnergy : |P.ion.energy| ≤ 2 := by
    simp only [div_eq_mul_inv, one_mul] at hEL hEU hD4
    exact abs_le.mpr ⟨by linarith only [hEL,hD4], by linarith only [hEU,inv_nonneg.mpr hD0.le]⟩
  obtain ⟨ρ,hρ,hc,hρ0,hs,_,hDecay,hw⟩ := ionNormWeakLower g P.ion P.hi.1
  have hUniform := hNorm g P.ion P.hi.1 P.hi.1.1 hEnergy hρ hc
  have hCompare := ionBridgeCompare hD hthreshold hM.le g hc hs hDecay
    (fun x _ => hUniform x) hw
  have hdensity : densityOf P.ion.spinor = contactSectorVectorDensity P.ion := by
    unfold densityOf contactSectorVectorDensity
    congr 1
    funext i x
    exact P.ion.length_sq x
  filter_upwards [hρ] with x hx hxW
  obtain ⟨i,hi⟩ := siteDistance_eq g x
  have hdr : 8 ≤ siteDistance g x := by
    have hh := hxW.2 i
    rw [dist_eq_norm_sub,hi] at hh
    linarith
  have hS := ionBridgeWeight_le_hydrogenSum (by linarith : 4 ≤ D) g hg hxW
  have hBound : √(ρ x) ≤ K * √(hydrogenSum g x) :=
    (hCompare x hdr).trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by dsimp [K]; ring))
  have hsq := pow_le_pow_left₀ (sqrt_nonneg _) hBound 2
  rw [← hdensity, ← hx, ← sq_sqrt (hρ0 x)]
  rwa [mul_pow,sq_sqrt (hydrogenSum_pos g x).le] at hsq

theorem physical_centeredBridgeComparison : CenteredBridgeComparison :=
  centeredBridgeComparison_of_ion eventually_ionBridgeDensity

end MolecularGround.Fractional.ReciprocalCrossing
