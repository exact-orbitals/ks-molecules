module

public import MolecularGround.Fractional.TrimerOddDirichlet
public import MolecularGround.Fractional.TrimerDirichletLocalPositive

/-! Positivity of the nonnegative Dirichlet orbital once the signed
absolute-value extension preserves its zero equation. -/

open Filter MeasureTheory Metric
open scoped InnerProductSpace Laplacian ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- The mirror half-space is convex, so the local positive lower bound
propagates to all of its interior. -/
theorem convex_positiveMirrorHalf : Convex ℝ g.positiveMirrorHalf := by
  let b := g.position 2 - g.position 1
  let L : R3 →L[ℝ] ℝ := innerSL ℝ b
  have he : g.positiveMirrorHalf = {x | L (g.position 1) + ‖b‖ ^ 2 / 2 < L x} := by
    ext x
    change (0 < ⟪x - g.position 1, b⟫_ℝ - ‖b‖ ^ 2 / 2) ↔
      ⟪b, g.position 1⟫_ℝ + ‖b‖ ^ 2 / 2 < ⟪b, x⟫_ℝ
    rw [inner_sub_left, real_inner_comm b (g.position 1), real_inner_comm b x]
    constructor <;> intro h <;> linarith
  rw [he]
  exact convex_halfSpace_gt L.isLinear _

/-- Once the absolute value of an odd zero-mode satisfies the same
interior distributional equation, it gives a positive Dirichlet generator
with an essential lower bound near each point of the half-space. -/
theorem positive_odd_generator_of_abs_equation {v u : R3 → ℝ} {du : Fin 3 → R3 → ℝ}
    (h : IsOrbitalSolution v u du 0) (hV : LocallyIntegrable v volume)
    (hvb : ∀ K, IsCompact K → ∃ C : ℝ, ∀ᵐ x, x ∈ K → v x ≤ C)
    (hOdd : ∀ x, u (g.reflect x) = -u x) (hNe : ¬ u =ᵐ[volume] 0)
    (hAbs : HasWeakLaplacianIn g.positiveMirrorHalf (fun x => |u x|) (fun x => 2 * (v x * |u x|))) :
    ∃ H : R3 → ℝ, H = g.positiveMirrorHalf.indicator (fun x => |u x|) ∧
      HasWeakLaplacianIn g.positiveMirrorHalf H (fun x => 2 * (v x * H x)) ∧
      ∀ a ∈ g.positiveMirrorHalf, ∃ R > 0, ∃ m > 0, ∀ᵐ x, x ∈ ball a R → m ≤ H x := by
  let Ω := g.positiveMirrorHalf
  let H : R3 → ℝ := Ω.indicator (fun x => |u x|)
  have hΩ : IsOpen Ω := g.isOpen_positiveMirrorHalf
  have hEq : HasWeakLaplacianIn Ω H (fun x => 2 * (v x * H x)) := by
    refine hAbs.congr_on (fun x hx => ?_) (fun x hx => ?_)
    · exact Set.indicator_of_mem hx _
    · change 2 * (v x * H x) = 2 * (v x * |u x|)
      rw [show H x = |u x| from Set.indicator_of_mem hx _]
  have hHloc : LocallyIntegrable H volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    exact ((h.hasH1Gradient.memLp.locallyIntegrable one_le_two).integrableOn_isCompact hK).abs.indicator
      hΩ.measurableSet
  have hHtop : LocallyMemLp Set.univ H ∞ := by
    intro K hk hc
    exact ((h.bounded K hk hc).abs.indicator hΩ.measurableSet.nullMeasurableSet)
  have hH0 : ∀ x, 0 ≤ H x := Set.indicator_nonneg fun x _ => abs_nonneg (u x)
  have hHne : ¬ ∀ᵐ x, x ∈ Ω → H x = 0 := by
    intro hzero
    apply g.odd_nonzero_on_positiveMirrorHalf hOdd hNe
    exact hzero.mono fun x hx hxΩ => by
      have he : H x = |u x| := Set.indicator_of_mem hxΩ _
      exact abs_eq_zero.mp (he.symm.trans (hx hxΩ))
  have hSeed := exists_positive_mass_seed hHloc (ae_of_all _ hH0) hΩ hHne
  have hVH : LocallyIntegrable (fun x => v x * H x) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    change Integrable (fun x => v x * H x) (volume.restrict K)
    refine ((hV.integrableOn_isCompact hK).smul_of_top_right
      (hHtop K (Set.subset_univ K) hK)).congr (ae_of_all _ fun x => ?_)
    change H x * v x = v x * H x
    ring
  refine ⟨H, rfl, hEq, locally_pos_of_connected_supersolution hHloc (ae_of_all _ hH0)
    hΩ g.convex_positiveMirrorHalf.isPreconnected (fun a S hS hSub => ?_) hSeed⟩
  obtain ⟨C, hC⟩ := hvb (closedBall a (6 * S)) (isCompact_closedBall _ _)
  refine ⟨2 * C, fun η hη hη0 hηS => ?_⟩
  have he := hEq η hη (hηS.trans hSub)
  simp only [smul_eq_mul] at he
  rw [he, ← integral_const_mul]
  have hL : Integrable (fun x => η x * (2 * (v x * H x))) := by
    have hScaled : LocallyIntegrable (fun x => 2 * (v x * H x)) volume := hVH.smul (2 : ℝ)
    exact hη.integrable_mul hScaled
  have hR := (hη.integrable_mul hHloc).const_mul (2 * C)
  refine integral_mono_ae hL hR (hC.mono fun x hx => ?_)
  by_cases hxs : x ∈ tsupport η
  · have ht := mul_le_mul_of_nonneg_right (hx (ball_subset_closedBall (hηS hxs)))
      (mul_nonneg (hη0 x) (hH0 x))
    dsimp only [smul_eq_mul]
    linarith
  · simp [image_eq_zero_of_notMem_tsupport hxs]

end MolecularGround.Fractional.EquilateralTrimer
