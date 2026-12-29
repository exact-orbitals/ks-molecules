module

public import MolecularGround.Fractional.TrimerProductDifferential
public import MolecularGround.Fractional.TrimerVacancyResidual
public import MolecularGround.Fractional.TrimerScalarBoundary
import all MolecularGround.Fractional.TrimerSignedReferenceResidual

/-! The global exterior vector reference and its two partial Laplacians. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace Laplacian ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicTrial

open AtomicProfile ReciprocalCrossing

variable {D R K κ : ℝ} (T : AtomicTrial R K) (g : EquilateralTrimer D)
  (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)

def vacancySpin (i : Fin 3) (y : Config 2) :=
  (1/√2 : ℝ) • (T.orderedSpin g v (i,false) y - T.orderedSpin g v (i,true) y)

def matchingVector (κ : ℝ) (x : R3) : TaggedSpace 2 :=
  ∑ i, (shiftedSite g κ x i / √π) • T.vacancyFiber g v hv i

def matchingProfile (κ : ℝ) (x : R3) (y : Config 2) : SpinAmplitude :=
  ∑ i, (shiftedSite g κ x i / √π) • T.vacancySpin g v i y

lemma orderedSpin_test (a : Fin 3 × Bool) : IsTest (T.orderedSpin g v a) := by
  let L := ((ContinuousLinearMap.id ℂ ℂ).smulRight (v a)).restrictScalars ℝ
  have h := siteProduct_test g T (occupiedSites a)
  exact ⟨L.contDiff.comp h.smooth,h.compact.comp_left L.map_zero⟩

lemma orderedSpin_lap (a : Fin 3 × Bool) (y : Config 2) :
    Δ (T.orderedSpin g v a) y = Δ (T.ionProduct g (occupiedSites a)) y • v a := by
  let L := ((ContinuousLinearMap.id ℂ ℂ).smulRight (v a)).restrictScalars ℝ
  exact (ContDiffAt.laplacian_CLM_comp_left (l := L)
    ((siteProduct_test g T (occupiedSites a)).smooth.contDiffAt.of_le (by simp)))

lemma vacancySpin_test (i : Fin 3) : IsTest (T.vacancySpin g v i) := by
  have h := T.orderedSpin_test g v
  exact ⟨((h (i,false)).smooth.sub (h (i,true)).smooth).const_smul _,
    ((h (i,false)).compact.sub (h (i,true)).compact).comp_left
      (g := fun u => (1/√2 : ℝ) • u) (smul_zero _)⟩

lemma vacancySpin_lap (i : Fin 3) (y : Config 2) :
    Δ (T.vacancySpin g v i) y = (1/√2 : ℝ) •
      (Δ (T.orderedSpin g v (i,false)) y - Δ (T.orderedSpin g v (i,true)) y) := by
  have h (a) : ContDiffAt ℝ 2 (T.orderedSpin g v a) y :=
    (T.orderedSpin_test g v a).smooth.contDiffAt.of_le (by simp)
  change Δ ((1/√2 : ℝ) • (T.orderedSpin g v (i,false) - T.orderedSpin g v (i,true))) y = _
  have hsub : ContDiffAt ℝ 2 (T.orderedSpin g v (i,false) - T.orderedSpin g v (i,true)) y := (h _).sub (h _)
  rw [InnerProductSpace.laplacian_smul _ hsub,ContDiffAt.laplacian_sub (h _) (h _)]

lemma matchingProfile_test (κ : ℝ) (x : R3) : IsTest (T.matchingProfile g v κ x) := by
  let u (i : Fin 3) := (shiftedSite g κ x i / √π) • T.vacancySpin g v i
  have h (i) : IsTest (u i) :=
    ⟨(T.vacancySpin_test g v i).smooth.const_smul (shiftedSite g κ x i / √π),(T.vacancySpin_test g v i).compact.comp_left
      (g := fun w => (shiftedSite g κ x i / √π) • w) (smul_zero _)⟩
  rw [show T.matchingProfile g v κ x = u 0 + u 1 + u 2 by
    funext y; simp [matchingProfile,Fin.sum_univ_three,u]]
  exact ⟨((h 0).smooth.add (h 1).smooth).add (h 2).smooth,
    ((h 0).compact.add (h 1).compact).add (h 2).compact⟩

lemma matchingProfile_lap (κ : ℝ) (x : R3) (y : Config 2) :
    Δ (T.matchingProfile g v κ x) y =
      ∑ i, (shiftedSite g κ x i / √π) • Δ (T.vacancySpin g v i) y := by
  let u (i : Fin 3) := (shiftedSite g κ x i / √π) • T.vacancySpin g v i
  have h (i) : ContDiffAt ℝ 2 (T.vacancySpin g v i) y :=
    (T.vacancySpin_test g v i).smooth.contDiffAt.of_le (by simp)
  have hu (i) : ContDiffAt ℝ 2 (u i) y := (h i).const_smul (shiftedSite g κ x i / √π)
  have h01 : ContDiffAt ℝ 2 (u 0 + u 1) y := (hu 0).add (hu 1)
  rw [show T.matchingProfile g v κ x = u 0 + u 1 + u 2 by
    funext z; simp [matchingProfile,Fin.sum_univ_three,u],
    ContDiffAt.laplacian_add h01 (hu _),
    ContDiffAt.laplacian_add (hu _) (hu _),Fin.sum_univ_three]
  simp only [u,InnerProductSpace.laplacian_smul _ (h _)]

lemma matchingVector_coe (κ : ℝ) (x : R3) :
    T.matchingVector g v hv κ x =ᵐ[volume] T.matchingProfile g v κ x := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i => (shiftedSite g κ x i / √π) • T.vacancyFiber g v hv i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (shiftedSite g κ x i / √π)
      (T.vacancyFiber g v hv i)),ae_all_iff.mpr (T.vacancyFiber_coe g v hv)] with y hy hs hu
  rw [matchingVector,hy,Finset.sum_apply,matchingProfile]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs i,Pi.smul_apply,hu i]
  rfl

def radialError (g : EquilateralTrimer D) (κ : ℝ) (x : R3) (i : Fin 3) :=
  (κ⁻¹-1) * ((κ⁻¹-1)+1) / (2 * ‖x-g.position i‖^2)

lemma matchingVector_smooth {x : R3} (hd : 0 < siteDistance g x) :
    ContDiffAt ℝ 2 (T.matchingVector g v hv κ) x := by
  apply ContDiffAt.sum
  intro i _
  have h := siteWeight_contDiffAt (κ := κ) (p := κ⁻¹-1)
    (sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le (siteDistance_le g x i))))
  simp only [shiftedSite,dist_eq_norm_sub]
  exact (h.div_const _).smul contDiffAt_const

lemma matchingVector_lap {x : R3} (hd : 0 < siteDistance g x) (hk : 0 < κ) :
    Δ (T.matchingVector g v hv κ) x =
      ∑ i, (shiftedSite g κ x i / √π) •
        ((2 * (κ^2/2-1/dist x (g.position i)+radialError g κ x i)) •
          T.vacancyFiber g v hv i) := by
  let w (i : Fin 3) (y : R3) := radialSiteWeight κ (κ⁻¹-1) ‖y - g.position i‖
  let L (i : Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((1/√π : ℝ) • T.vacancyFiber g v hv i)
  let u i := L i ∘ w i
  have hx (i) := sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le (siteDistance_le g x i)))
  have h (i) : ContDiffAt ℝ 2 (w i) x := siteWeight_contDiffAt (hx i)
  have hu (i) : ContDiffAt ℝ 2 (u i) x := (L i).contDiff.comp_contDiffAt x (h i)
  have he : T.matchingVector g v hv κ = u 0 + u 1 + u 2 := by
    funext y
    simp [matchingVector,Fin.sum_univ_three,u,L,w,shiftedSite,dist_eq_norm_sub,smul_smul,
      div_eq_mul_inv]
  have h01 : ContDiffAt ℝ 2 (u 0 + u 1) x := (hu 0).add (hu 1)
  rw [he,ContDiffAt.laplacian_add h01 (hu _),
    ContDiffAt.laplacian_add (hu _) (hu _),← Fin.sum_univ_three (fun i => Δ (u i) x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : Δ (w i) x = 2 * (κ^2/2-1/‖x-g.position i‖+radialError g κ x i) * w i x :=
    siteWeight_lap_defect hk rfl (hx i)
  rw [show Δ (u i) x = L i (Δ (w i) x) from
    ContDiffAt.laplacian_CLM_comp_left (l := L i) (h i),hw]
  simp only [L,w,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    shiftedSite,dist_eq_norm_sub,smul_smul]
  congr 1
  ring

end MolecularGround.Fractional.Trimer.AtomicTrial
