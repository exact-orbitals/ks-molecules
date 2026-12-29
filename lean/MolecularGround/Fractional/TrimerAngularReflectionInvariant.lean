module

public import MolecularGround.Fractional.TrimerAngularRescale
public import MolecularGround.Analysis.Rotation
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The geodesic bisector reflection and exact invariance of the angular operator. -/

open Filter Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Reflect through the plane of the geodesic bisector of two points on
the same sphere. The normal is their difference in the centered frame. -/
def angularBisectorReflection (a b : R3) : R3 ≃ₗᵢ[ℝ] R3 :=
  (ℝ ∙ (a - b))ᗮ.reflection

theorem angularBisector_swaps {a b : R3} (h : ‖a‖ = ‖b‖) :
    angularBisectorReflection a b a = b ∧ angularBisectorReflection a b b = a := by
  have ha : angularBisectorReflection a b a = b := Submodule.reflection_sub h
  refine ⟨ha, ?_⟩
  have hI : (angularBisectorReflection a b).symm b = a := by
    calc
      _ = (angularBisectorReflection a b).symm (angularBisectorReflection a b a) :=
        congrArg (angularBisectorReflection a b).symm ha.symm
      _ = a := LinearIsometryEquiv.symm_apply_apply _ _
  simpa only [angularBisectorReflection, Submodule.reflection_symm] using hI

theorem angularBisector_fixed {a b x : R3} (h : x ∈ (ℝ ∙ (a - b))ᗮ) :
    angularBisectorReflection a b x = x :=
  Submodule.reflection_mem_subspace_eq_self h

/-- The local Laplacian commutes with each orthogonal reflection. No global
extension is used in the statement. -/
theorem local_laplacian_comp_isometry (T : R3 ≃ₗᵢ[ℝ] R3)
    {Ω : Set R3} (hΩ : IsOpen Ω) {f : R3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {x : R3} (hx : T x ∈ Ω) :
    Δ (f ∘ T) x = Δ f (T x) := by
  obtain ⟨F, hF, hEq⟩ := scalar_local_extension hΩ hf hx
  have hEqT : F ∘ T =ᶠ[𝓝 x] f ∘ T := hEq.comp_tendsto T.continuous.continuousAt
  rw [← scalar_laplacian_congr hEqT, ← scalar_laplacian_congr hEq]
  exact laplacian_comp_isometry T hF x

/-- The radius-sphere angular term itself commutes with reflection, by
subtracting the equal radial derivatives in the two polar identities. -/
theorem local_angularLaplacian_comp_isometry (T : R3 ≃ₗᵢ[ℝ] R3)
    {Ω : Set R3} (hΩ : IsOpen Ω) {f : R3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {dir : R3} (hdir : ‖dir‖ = 1) {r : ℝ} (hr : 0 < r) (hx : T (r • dir) ∈ Ω) :
    angularLaplacian (f ∘ T) (r • dir) = angularLaplacian f (T (r • dir)) := by
  have hT (s : ℝ) : T (s • dir) = s • T dir := T.map_smul s dir
  have hF : ContDiffOn ℝ ∞ (f ∘ T) (T ⁻¹' Ω) :=
    hf.comp T.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hIso : IsOpen (T ⁻¹' Ω) := hΩ.preimage T.continuous
  have hDir : ‖T dir‖ = 1 := (T.norm_map dir).trans hdir
  have hLeft := scalar_polar_laplacian_local hIso hF dir hdir hr
    (show r • dir ∈ T ⁻¹' Ω from hx)
  have hRight := scalar_polar_laplacian_local hΩ hf (T dir) hDir hr (hT r ▸ hx)
  have hLine : (fun s : ℝ => (f ∘ T) (s • dir)) = fun s => f (s • T dir) := by
    funext s
    exact congrArg f (hT s)
  rw [local_laplacian_comp_isometry T hΩ hf hx, hLine, hT r] at hLeft
  rw [hT r]
  have hEq := hLeft.symm.trans hRight
  have hA : 0 < 1 / r ^ 2 := by positivity
  simp only [smul_eq_mul] at hEq
  exact (mul_left_cancel₀ hA.ne' (show (1 / r ^ 2) * angularLaplacian (f ∘ T) (r • dir) =
    (1 / r ^ 2) * angularLaplacian f (r • T dir) by linarith only [hEq]))

/-- The full same-gauge operator commutes with the same reflection. -/
theorem carrierGauge_reflection (T : R3 ≃ₗᵢ[ℝ] R3)
    {Ω : Set R3} (hΩ : IsOpen Ω) {f : R3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {dir : R3} (hdir : ‖dir‖ = 1) {r κ p : ℝ} (hr : 0 < r) (hx : T (r • dir) ∈ Ω) :
    gaugeDrift (fun x => carrierWeight κ p ‖x‖) (f ∘ T) (r • dir) =
      gaugeDrift (fun x => carrierWeight κ p ‖x‖) f (T (r • dir)) := by
  have hT (s : ℝ) : T (s • dir) = s • T dir := T.map_smul s dir
  have hF : ContDiffOn ℝ ∞ (f ∘ T) (T ⁻¹' Ω) :=
    hf.comp T.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hIso : IsOpen (T ⁻¹' Ω) := hΩ.preimage T.continuous
  have hDir : ‖T dir‖ = 1 := (T.norm_map dir).trans hdir
  have hLine : (fun s : ℝ => (f ∘ T) (s • dir)) = fun s => f (s • T dir) := by
    funext s
    exact congrArg f (hT s)
  rw [carrierGauge_polar hIso hF hdir hr (show r • dir ∈ T ⁻¹' Ω from hx), hLine,
    local_angularLaplacian_comp_isometry T hΩ hf hdir hr hx, hT r,
    carrierGauge_polar hΩ hf hDir hr (hT r ▸ hx)]

/-- Reflected signed source: the actual common-gauge residual doubles at
most. The mirrored value uses the same function and the same weight. -/
theorem carrierGauge_reflectedSource_bound (T : R3 ≃ₗᵢ[ℝ] R3)
    {Ω : Set R3} (hΩ : IsOpen Ω) {f : R3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {dir : R3} (hdir : ‖dir‖ = 1) {D r κ p C : ℝ}
    (hr : 0 < r) (hx : r • dir ∈ Ω) (hTx : T (r • dir) ∈ Ω)
    (hL : |(r ^ 2 / D ^ 2) * gaugeDrift (fun x => carrierWeight κ p ‖x‖) f (r • dir)| ≤ C)
    (hR : |(r ^ 2 / D ^ 2) * gaugeDrift (fun x => carrierWeight κ p ‖x‖) f (T (r • dir))| ≤ C) :
    |(r ^ 2 / D ^ 2) *
      gaugeDrift (fun x => carrierWeight κ p ‖x‖) (fun x => f x - f (T x)) (r • dir)| ≤ 2 * C := by
  let x := r • dir
  let w := fun y : R3 => carrierWeight κ p ‖y‖
  let F := f ∘ T
  have hf' : ContDiffAt ℝ 2 f x := (hf.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)
  have hF' : ContDiffAt ℝ 2 F x :=
    (((hf.contDiffAt (hΩ.mem_nhds hTx)).of_le (by simp)).comp x T.contDiff.contDiffAt)
  have hSub : gaugeDrift w (fun x => f x - F x) x = gaugeDrift w f x - gaugeDrift w F x := by
    have hd (i : Fin 3) : partialDeriv i (fun x => f x - F x) x =
        partialDeriv i f x - partialDeriv i F x := by
      unfold partialDeriv
      rw [fderiv_fun_sub (hf'.differentiableAt (by simp)) (hF'.differentiableAt (by simp))]
      rfl
    unfold gaugeDrift
    have hLap : Δ (fun y => f y - F y) x = Δ f x - Δ F x := hf'.laplacian_sub hF'
    rw [hLap]
    simp_rw [hd, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hInv : gaugeDrift w F x = gaugeDrift w f (T x) :=
    carrierGauge_reflection T hΩ hf hdir hr hTx
  change |(r ^ 2 / D ^ 2) * gaugeDrift w (fun x => f x - F x) x| ≤ _
  rw [hSub, hInv, mul_sub]
  have h := (abs_sub _ _).trans (add_le_add hL hR)
  linarith only [h]

end MolecularGround.Fractional.ReciprocalCrossing
