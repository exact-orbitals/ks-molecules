module

public import MolecularGround.Fractional.TrimerOddLowerComparison
public import MolecularGround.Fractional.TrimerCrossingSlopeEnergy
public import MolecularGround.Fractional.TrimerSignedMatchingEndpointMargin
import all MolecularGround.Fractional.TrimerSignedMatchingEndpointMargin

/-! Compact inner directions and an open crossing patch for the physical signed slope. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

def crossingPatch (D : ℝ) : Set R3 :=
  {u | D * u 0 ∈ Ioo (0:ℝ) 1 ∧ D * u 1 ∈ Ioo (1/2:ℝ) (3/2) ∧ 0 < u 2}

def innerDirections (D μ : ℝ) : Set R3 :=
  (fun p : ℝ × ℝ => crossingChart D (chartPoint 1 p.1 p.2)) ''
    (Icc μ (1-μ) ×ˢ Icc (3/4:ℝ) (5/4))

lemma crossingPatch_open (D : ℝ) : IsOpen (crossingPatch D) := by
  unfold crossingPatch
  simp only [Set.ofPred_and]
  exact (isOpen_Ioo.preimage (show Continuous (fun u : R3 => D*u 0) by fun_prop)).inter
    ((isOpen_Ioo.preimage (show Continuous (fun u : R3 => D*u 1) by fun_prop)).inter
      (isOpen_lt continuous_const (by fun_prop)))

lemma innerDirections_compact (D μ : ℝ) : IsCompact (innerDirections D μ) := by
  apply (isCompact_Icc.prod isCompact_Icc).image
  apply (crossingChart_continuous D).comp
  have h : Continuous (fun p : ℝ × ℝ => chartPoint 1 p.1 p.2) := by
    unfold chartPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact h

variable {D μ s ξ ζ : ℝ}

lemma innerDirections_subset (hD : 3 ≤ D) (hμ : 0 < μ) :
    innerDirections D μ ⊆ crossingPatch D := by
  rintro _ ⟨⟨ξ,ζ⟩,⟨hξ,hζ⟩,rfl⟩
  have hd : 0 < D := by linarith
  change ξ ∈ Icc μ (1-μ) at hξ
  change ζ ∈ Icc (3/4:ℝ) (5/4) at hζ
  have hx : ξ ∈ Icc (0:ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hz : ζ ∈ Icc (1/2:ℝ) (3/2) := ⟨by linarith [hζ.1],by linarith [hζ.2]⟩
  have hp := (signedEvenRectangle_chart hD le_rfl hx hz).2.2.2.1
  refine ⟨?_,?_,?_⟩
  · change D * (1*ξ/D) ∈ Ioo (0:ℝ) 1
    rw [one_mul,mul_div_cancel₀ _ hd.ne']
    exact ⟨by linarith [hξ.1],by linarith [hξ.2]⟩
  · change D * (1*ζ/D) ∈ Ioo (1/2:ℝ) (3/2)
    rw [one_mul,mul_div_cancel₀ _ hd.ne']
    exact ⟨by linarith [hζ.1],by linarith [hζ.2]⟩
  change 0 < 1 * north D (chartPoint 1 ξ ζ) / D
  exact div_pos (by linarith) hd

lemma innerDirections_mem (hD : 3 ≤ D) (hμ : 0 < μ)
    (hs : 2*D^2 ≤ s) (hξ : ξ ∈ Icc μ (1-μ)) (hζ : ζ ∈ Icc (3/4:ℝ) (5/4)) :
    unitDirection (crossingChart D (chartPoint s ξ ζ)) ∈ innerDirections D μ := by
  have hd : 0 < D := by linarith
  have hp : 0 < s := by nlinarith
  have hx : ξ ∈ Icc (0:ℝ) 1 := ⟨by linarith [hξ.1],by linarith [hξ.2]⟩
  have hz : ζ ∈ Icc (1/2:ℝ) (3/2) := ⟨by linarith [hζ.1],by linarith [hζ.2]⟩
  have hn := norm_crossingChart hd (signedEvenRectangle_chart hD hs hx hz).1
  refine ⟨(ξ,ζ),⟨hξ,hζ⟩,?_⟩
  have he : radialScale s (chartPoint 1 ξ ζ) = chartPoint s ξ ζ := by
    ext i;fin_cases i <;> simp [chartPoint,radialScale]
  change ‖crossingChart D (chartPoint s ξ ζ)‖ = s at hn
  rw [unitDirection,hn,← he,crossingChart_radialScale,inv_smul_smul₀ hp.ne']


lemma patch_coordinates (hD : 3 ≤ D) {x : R3} (hx : x ∈ outerDirections (2*D^2) (crossingPatch D)) :
    ∃ ξ ∈ Ioo (0:ℝ) 1, ∃ ζ ∈ Icc (1/2:ℝ) (3/2),
      crossingChart D (chartPoint ‖x‖ ξ ζ) = x := by
  have hd : 0 < D := by linarith
  have hu : x ∈ upperHalf := by
    have h := hx.2.2.2
    change 0 < ‖x‖⁻¹ * x 2 at h
    exact pos_of_mul_pos_right h (inv_nonneg.mpr (norm_nonneg _))
  refine ⟨_,hx.2.1,_,Ioo_subset_Icc_self hx.2.2.1,?_⟩
  have he : crossingCoordinates D x = chartPoint ‖x‖ (D * unitDirection x 0) (D * unitDirection x 1) := by
    ext i
    fin_cases i <;> simp [crossingCoordinates,chartPoint,unitDirection,div_eq_mul_inv] <;> ring
  rw [← he]
  exact (chart_coordinates hd hu).2

lemma patch_cap (hD : 3 ≤ D) :
    outerDirections (2*D^2) (crossingPatch D) ⊆
      signedExteriorCap D (D^2/2) 6 (EuclideanSpace.single 2 1) ∩ {x | 0 < x 1} := by
  intro x hx
  obtain ⟨ξ,hξ,ζ,hζ,he⟩ := patch_coordinates hD hx
  have hc := evenChartPoint_farCap hD (show 2*D^2 ≤ ‖x‖ from hx.1.le) (Ioo_subset_Icc_self hξ) hζ
  rw [he] at hc
  refine ⟨hc,?_⟩
  have h := hx.2.2.1.1
  change 1/2 < D * (‖x‖⁻¹ * x 1) at h
  have hu := pos_of_mul_pos_right (by linarith : 0 < D * (‖x‖⁻¹ * x 1)) (by linarith)
  exact pos_of_mul_pos_right hu (inv_nonneg.mpr (norm_nonneg _))

lemma patch_gradient (hD : 3 ≤ D) {d : ℝ} (hd : 0 < d)
    {B : R3 → ℝ}
    (hB : ContDiffOn ℝ ∞ B (signedExteriorCap D (D^2/2) 6 (EuclideanSpace.single 2 1)))
    (hslope : ∀ s ≥ 2*D^2, ∀ ζ ∈ Icc (1/2:ℝ) (3/2), ∀ ξ ∈ Ioo (0:ℝ) 1,
      d ≤ deriv (fun u => B (crossingChart D (chartPoint s u ζ))) ξ)
    (x : R3) (hx : x ∈ outerDirections (2*D^2) (crossingPatch D)) :
    (d*D/2)^2 / ‖x‖^2 ≤ ∑ i, partialDeriv i B x ^ 2 := by
  obtain ⟨ξ,hξ,ζ,hζ,he⟩ := patch_coordinates hD hx
  have hD₀ : 0 < D := by linarith
  have hR : 2*D^2 ≤ ‖x‖ := hx.1.le
  obtain ⟨_,_,hm,hN,_⟩ := signedEvenRectangle_chart hD hR (Ioo_subset_Icc_self hξ) hζ
  have hb : DifferentiableAt ℝ B (crossingChart D (chartPoint ‖x‖ ξ ζ)) := by
    rw [he]
    exact (hB.differentiableOn (by simp) x (patch_cap hD hx).1).differentiableAt
      ((signedExteriorCap_isOpen hD₀.ne' _).mem_nhds (patch_cap hD hx).1)
  have h := crossingSlope_physicalGradient hD₀ (by nlinarith : 0 < ‖x‖) hm
    (by norm_num : (0:ℝ)<2) hN hd hb (hslope _ hR _ hζ _ hξ)
  rwa [he,show (1:ℝ) + 2/2 = 2 by norm_num] at h

end MolecularGround.Fractional.ReciprocalCrossing
