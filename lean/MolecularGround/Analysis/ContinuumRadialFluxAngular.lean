module
public import MolecularGround.Analysis.ContinuumRadialFluxFields
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Laplacian Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRadialFluxGreen_self (u : R3 → ℂ) (V : R3 → ℝ)
    (U : Set R3) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (r : ℝ)
    (hr : ∀ x:R3,x≠0 → scalarSpherePoint r x∈U) :
    continuumSpherePair (continuumEigenRadialValue u r)
      (continuumEigenRadialValue (angularLaplacian u) r) = -(continuumPhysicalRadialFluxData u V).C r := by
  have h := continuumSphereGreen u u U hU hu hu r hr
  change continuumSpherePair (fun dir : ContinuumSphere => u (r • (dir:R3)))
      (fun dir => angularLaplacian u (r • (dir:R3))) =
      -(1/2:ℝ)*∑ i : Fin 3,∑ j : Fin 3,continuumSpherePair
        (fun dir=>angularRotation i j u (r • (dir:R3))) (fun dir=>angularRotation i j u (r • (dir:R3))) at h
  unfold continuumPhysicalRadialFluxData continuumEigenRadialValue
  simp only [continuumSpherePair_smul_left,continuumSpherePair_smul_right]
  rw [h]
  simp only [←Finset.mul_sum]
  ring

theorem continuumRadialFluxGreen_mixed (u : R3 → ℂ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (r : ℝ)
    (hr : ∀ x:R3,x≠0 → scalarSpherePoint r x∈U)
    (hs : ∀ dir : ContinuumSphere,r • (dir:R3)∈U) :
    continuumSpherePair (continuumEigenRadialFirst u r) (continuumEigenRadialValue (angularLaplacian u) r) =
      -(1/2:ℝ)*∑ i : Fin 3,∑ j : Fin 3,continuumSpherePair
        (continuumEigenRadialFirst (angularRotation i j u) r) (continuumEigenRadialValue (angularRotation i j u) r) := by
  let F := continuumRadialFluxFirstField u
  have h := continuumSphereGreen F u U hU (continuumRadialFluxFirstField_smooth u U hU hu) hu r hr
  change continuumSpherePair (fun dir : ContinuumSphere=>F (r • (dir:R3))) (fun dir=>angularLaplacian u (r • (dir:R3))) =
      -(1/2:ℝ)*∑ i : Fin 3,∑ j : Fin 3,continuumSpherePair
        (fun dir=>angularRotation i j F (r • (dir:R3))) (fun dir=>angularRotation i j u (r • (dir:R3))) at h
  have hF : continuumEigenRadialFirst u r = fun dir : ContinuumSphere=>F (r • (dir:R3)) :=
    funext fun dir=>continuumRadialFluxFirstField_eq u U hU hu r dir (hs dir)
  have hR (i j : Fin 3) : continuumEigenRadialFirst (angularRotation i j u) r =
      fun dir : ContinuumSphere=>angularRotation i j F (r • (dir:R3)) := by
    funext dir
    rw [continuumRadialFluxFirstField_eq _ U hU (continuumRotation_smooth_local hU hu i j) r dir (hs dir)]
    exact (continuumRadialFluxFirstField_rotation u U hU hu _ (hs dir) i j).symm
  rw [hF]
  simp_rw [hR]
  unfold continuumEigenRadialValue
  simp only [continuumSpherePair_smul_right]
  rw [h]
  simp only [←Finset.mul_sum]
  ring

theorem continuumRadialFluxC_deriv (u : R3 → ℂ) (V : R3 → ℝ) (U : Set R3) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (r d : ℝ) (hd : 0<d)
    (hShell : ∀ t∈Icc (r-d) (r+d),∀ dir : ContinuumSphere,t • (dir:R3)∈U) :
    HasDerivAt (continuumPhysicalRadialFluxData u V).C
      (∑ i : Fin 3,∑ j : Fin 3,continuumSpherePair (continuumEigenRadialFirst (angularRotation i j u) r)
         (continuumEigenRadialValue (angularRotation i j u) r)) r := by
  have h (i j : Fin 3) : HasDerivAt (fun t=>continuumSpherePair
      (continuumEigenRadialValue (angularRotation i j u) t) (continuumEigenRadialValue (angularRotation i j u) t))
      (2*continuumSpherePair (continuumEigenRadialFirst (angularRotation i j u) r)
         (continuumEigenRadialValue (angularRotation i j u) r)) r := by
    let f := angularRotation i j u
    have hf := continuumRotation_smooth_local hU hu i j
    have hV := continuumRadialValue_continuousOn f U hf.continuousOn r d hShell
    have hD := continuumRadialFirst_continuousOn f U hU hf r d hShell
    have hJet : ∀ t∈Icc (r-d) (r+d),∀ dir,HasDerivAt (fun s=>continuumEigenRadialValue f s dir) (continuumEigenRadialFirst f t dir) t :=
      fun t ht dir => continuumEigenRadial_hasDerivAt f U hU hf t dir (hShell t ht dir)
    have hh := continuumSpherePair_hasDerivAt _ _ _ _ r d hd hV hV hD hD hJet hJet
    rw [continuumSpherePair_symm (continuumEigenRadialValue f r) (continuumEigenRadialFirst f r),←two_mul] at hh
    exact hh
  have hsum := HasDerivAt.sum (fun i (_ : i∈Finset.univ)=>HasDerivAt.sum (fun j (_ : j∈Finset.univ)=>h i j))
  have h' := hsum.const_mul (1/2:ℝ)
  change HasDerivAt (continuumPhysicalRadialFluxData u V).C _ r at h'
  simp only [←Finset.mul_sum] at h'
  simpa only [←mul_assoc,show (1/2:ℝ)*2=1 by norm_num,one_mul] using h'

end MolecularGround
