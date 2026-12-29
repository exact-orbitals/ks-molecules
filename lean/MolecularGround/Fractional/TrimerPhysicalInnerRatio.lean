module

public import MolecularGround.Fractional.TrimerCenteredObstruction
public import MolecularGround.Fractional.TrimerInnerDirections
public import MolecularGround.Fractional.TrimerPhysicalOddLower

/-! The positive ratio on a fixed inner crossing rectangle of the same physical pair. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem physicalInnerRatio_of_mixedLower : PhysicalInnerRatio := by
  intro μ hμ _
  filter_upwards [eventually_physicalOddLower_of_signedGradient,eventually_physicalProjected_annuli,
    eventually_ge_atTop (3:ℝ)] with D hLower hAnn hD
  intro g hg P b hb hbe B d hd hslope t ht ht' r q hre hr hrS hq hqp hqd
  have hD₀ : 0 < D := by linarith
  have hSize (i : Fin 3) : ‖g.position i‖ ≤ D := by
    rw [hg]
    have hSq := (centeredVertex_geometry D i).2
    exact (sq_le_sq₀ (norm_nonneg _) hD₀.le).1 (by nlinarith [sq_nonneg D])
  obtain ⟨ρ,hρ,hρc,_⟩ := neutralSmoothDensityData P.hn.1
  have hB := (hAnn g hg P hb hbe hρc hρ).1
  have hpatch := patch_cap hD
  have hsub := hpatch.trans (odd_cap_subset hD hSize)
  obtain ⟨R,k,hk,h⟩ := hLower g hg P ht (by linarith) hb hbe hr.continuous hr.positive hre hrS
    (innerDirections_compact D μ) (crossingPatch_open D) (innerDirections_subset hD hμ)
    (by positivity : 0 < 2*D^2) (by positivity : 0 < d*D/2)
    (hpatch.trans inter_subset_left) (patch_gradient hD hd hB hslope)
    (hq.mono hsub) (fun x hx => hqp x (hsub hx))
    (hqd.mono fun x h hx => h (hsub hx))
  refine ⟨max R (2*D^2), k, hk, fun s hs ζ hζ ξ hξ => ?_⟩
  have hs' := (le_max_right _ _).trans hs
  apply h _ _ (innerDirections_mem hD hμ hs' hξ hζ)
  have hsrc := (signedEvenRectangle_chart hD hs'
    (show ξ ∈ Icc (0:ℝ) 1 from ⟨by linarith [hξ.1],by linarith [hξ.2]⟩)
    (show ζ ∈ Icc (1/2:ℝ) (3/2) from ⟨by linarith [hζ.1],by linarith [hζ.2]⟩)).1
  rw [norm_crossingChart hD₀ hsrc]
  exact (le_max_left _ _).trans hs

end MolecularGround.Fractional.ReciprocalCrossing
