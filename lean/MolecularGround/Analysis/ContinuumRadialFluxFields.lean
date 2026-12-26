module
public import MolecularGround.Analysis.ContinuumRadialEigenJets
public import MolecularGround.Analysis.ContinuumEulerRotation
public import MolecularGround.Analysis.ContinuumSphereFluxPairing
public import MolecularGround.Analysis.ContinuumRadialFluxIdentities
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Laplacian Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumRadialFluxFirstField (u : R3 → ℂ) (x : R3) : ℂ :=
  u x+radialEuler u x

theorem continuumRadialFluxFirstField_eq (u : R3 → ℂ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (r : ℝ) (dir : ContinuumSphere) (hx : r • (dir:R3)∈U) :
    continuumEigenRadialFirst u r dir=continuumRadialFluxFirstField u (r • (dir:R3)) := by
  unfold continuumEigenRadialFirst continuumRadialFluxFirstField
  rw [continuumEuler_radial_deriv_local hU hu r (dir:R3) hx]

theorem continuumRadialFluxFirstField_smooth (u : R3 → ℂ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (continuumRadialFluxFirstField u) U :=
  hu.add (continuumEuler_smooth_local hU hu)

theorem continuumRadialFluxFirstField_rotation (u : R3 → ℂ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (x : R3) (hx : x∈U) (i j : Fin 3) :
    angularRotation i j (continuumRadialFluxFirstField u) x =
      continuumRadialFluxFirstField (angularRotation i j u) x := by
  obtain ⟨F,hF,hEq⟩ := scalar_local_extension hU hu hx
  have h1 : continuumRadialFluxFirstField F=ᶠ[𝓝 x] continuumRadialFluxFirstField u := hEq.add (continuumEuler_congr hEq)
  have h2 := scalar_rotation_congr hEq i j
  have h3 : continuumRadialFluxFirstField (angularRotation i j F)=ᶠ[𝓝 x] continuumRadialFluxFirstField (angularRotation i j u) :=
    h2.add (continuumEuler_congr h2)
  rw [←(scalar_rotation_congr h1 i j).eq_of_nhds,←h3.eq_of_nhds]
  unfold continuumRadialFluxFirstField
  rw [angularRotation_add hF (continuumEuler_smooth hF),continuumEulerRotation_comm hF]

/-- Joint continuity of a smooth exterior field along radial and angular
variables on a fixed compact radial shell. -/
theorem continuumSphereField_continuousOn {G : Type*} [TopologicalSpace G]
    (f : R3 → G) (U : Set R3) (hf : ContinuousOn f U) (r d : ℝ)
    (hShell : ∀ t∈Icc (r-d) (r+d),∀ dir : ContinuumSphere,t • (dir:R3)∈U) :
    ContinuousOn (fun p : ℝ × ContinuumSphere => f (p.1 • (p.2:R3))) (Icc (r-d) (r+d) ×ˢ univ) := by
  have hmap : Continuous (fun p : ℝ × ContinuumSphere => p.1 • (p.2:R3)) :=
    continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  exact hf.comp hmap.continuousOn (fun p hp=>hShell p.1 hp.1 p.2)

theorem continuumRadialValue_continuousOn (u : R3 → ℂ) (U : Set R3) (hu : ContinuousOn u U) (r d : ℝ)
    (hShell : ∀ t∈Icc (r-d) (r+d),∀ dir : ContinuumSphere,t • (dir:R3)∈U) :
    ContinuousOn (fun p : ℝ × ContinuumSphere=>continuumEigenRadialValue u p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ) :=
  continuous_fst.continuousOn.smul (continuumSphereField_continuousOn u U hu r d hShell)

theorem continuumRadialFirst_continuousOn (u : R3 → ℂ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (r d : ℝ)
    (hShell : ∀ t∈Icc (r-d) (r+d),∀ dir : ContinuumSphere,t • (dir:R3)∈U) :
    ContinuousOn (fun p : ℝ × ContinuumSphere=>continuumEigenRadialFirst u p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ) := by
  apply (continuumSphereField_continuousOn _ U (continuumRadialFluxFirstField_smooth u U hU hu).continuousOn r d hShell).congr
  intro p hp
  exact continuumRadialFluxFirstField_eq u U hU hu p.1 p.2 (hShell p.1 hp.1 p.2)

theorem continuumRadialSecond_continuousOn (u : R3 → ℂ) (V : R3 → ℝ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (hV : ContinuousOn V U) (r d : ℝ) (hR : 0<r-d)
    (hShell : ∀ t∈Icc (r-d) (r+d),∀ dir : ContinuumSphere,t • (dir:R3)∈U) :
    ContinuousOn (fun p : ℝ × ContinuumSphere=>continuumEigenRadialSecond u V p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ) := by
  unfold continuumEigenRadialSecond
  have hinv : ContinuousOn (fun p : ℝ × ContinuumSphere => p.1⁻¹) (Icc (r-d) (r+d) ×ˢ univ) :=
    continuous_fst.continuousOn.inv₀ (fun p hp => (hR.trans_le hp.1.1).ne')
  exact ((continuumSphereField_continuousOn V U hV r d hShell).smul
      (continuumRadialValue_continuousOn u U hu.continuousOn r d hShell)).sub
    (hinv.smul (continuumSphereField_continuousOn _ U (continuumLaplacian_smooth_local hU hu).continuousOn r d hShell))

/-- Physical sphere-integrated radial data, with angular kinetic term
normalized by the half ordered-pair convention. -/
def continuumPhysicalRadialFluxData (u : R3 → ℂ) (V : R3 → ℝ) : ContinuumRadialFluxData where
  A r := continuumSpherePair (continuumEigenRadialValue u r) (continuumEigenRadialValue u r)
  B r := continuumSpherePair (continuumEigenRadialFirst u r) (continuumEigenRadialFirst u r)
  C r := (1/2:ℝ)*∑ i : Fin 3,∑ j : Fin 3,continuumSpherePair
      (continuumEigenRadialValue (angularRotation i j u) r) (continuumEigenRadialValue (angularRotation i j u) r)
  D r := continuumSpherePair (continuumEigenRadialValue u r) (continuumEigenRadialFirst u r)
  P r := continuumSpherePair (continuumEigenRadialValue u r) (fun dir=>V (r • (dir:R3)) • continuumEigenRadialValue u r dir)
  Q r := continuumSpherePair (continuumEigenRadialValue u r) (fun dir=>deriv (fun t : ℝ=>V (t • (dir:R3))) r • continuumEigenRadialValue u r dir)

end MolecularGround
