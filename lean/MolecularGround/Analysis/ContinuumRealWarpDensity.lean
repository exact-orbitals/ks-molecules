module
public import MolecularGround.Analysis.ContinuumRealWarpJets
public import MolecularGround.Analysis.ContinuumComplexContourParameter
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumComplexContourQ_realWarp (θ : ℝ→ℝ) (σ r : ℝ) :
    continuumComplexContourQ r (-(σ:ℂ)*Complex.I*(θ r:ℂ))=(continuumRealDistortion θ σ r:ℂ) := by
  unfold continuumComplexContourQ continuumRealDistortion
  push_cast
  congr 1
  congr 1
  linear_combination -((σ:ℂ)*(θ r:ℂ))*Complex.I_sq

theorem continuumComplexContourQP_realWarp (θ : ℝ→ℝ) (σ r : ℝ) :
    continuumComplexContourQP (-(σ:ℂ)*Complex.I*(θ r:ℂ)) (-(σ:ℂ)*Complex.I*(r*deriv θ r:ℝ)) =
      (continuumRealDistortionSlope θ σ r:ℂ) := by
  unfold continuumComplexContourQP continuumRealDistortionSlope
  push_cast
  congr 1
  · congr 1
    linear_combination -((σ:ℂ)*(θ r:ℂ))*Complex.I_sq
  · linear_combination -((σ:ℂ)*(r:ℂ)*((deriv θ r:ℝ):ℂ))*Complex.I_sq

def continuumComplexReducedDensity (r : ℝ) (q p U E : ℂ) (dir : R3)
    (w v : Option (Fin 3)→ℂ) : ℂ :=
  (1/(2*p))*continuumRadialJetPair r dir w v+
    (p*(r:ℂ)^2/(2*q^2))*continuumAngularJetPair dir w v+
    p*(U-E)*w none*v none

theorem continuumWarpJet_density (L H : ℂ) (r q : ℝ) (dir : R3)
    (w v : Option (Fin 3)→ℂ) (U E : ℂ)
    (hL : L≠0) (hr : r≠0) (hp : L*(1+H*(r:ℂ))≠0)
    (hdir : ∑ i : Fin 3,dir i^2=1) (hq : (q:ℂ)=L*(r:ℂ)) :
    let K₀ := H*L*(w none+L*(r:ℂ)*(∑ i : Fin 3,(dir i:ℂ)*w (some i)))
    let K₁ := H*L*(v none+L*(r:ℂ)*(∑ i : Fin 3,(dir i:ℂ)*v (some i)))
    let p := L*(1+H*(r:ℂ))
    continuumComplexReducedDensity r (q:ℂ) p U E dir (continuumWarpJet L K₀ dir w) (continuumWarpJet L K₁ dir v) =
      L^2*p*((1/2:ℂ)*continuumRadialJetPair q dir w v+(1/2:ℂ)*continuumAngularJetPair dir w v+(U-E)*w none*v none) := by
  intro K₀ K₁ p
  unfold continuumComplexReducedDensity
  rw [continuumWarpJet_radial_pair L H r dir w v hL hr hdir q hq,
    continuumWarpJet_angular_pair L K₀ K₁ dir w v hdir]
  simp only [continuumWarpJet]
  rw [hq]
  have hr' : (r:ℂ)≠0 := by exact_mod_cast hr
  have hp' : p≠0 := hp
  field_simp [hr',hL,hp']
  ring

end MolecularGround
