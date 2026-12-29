module

public import MolecularGround.Fractional.TrimerAngularRescale
public import MolecularGround.Analysis.PartialDeriv
public import MolecularGround.Analysis.RadialWeight

/-! Spherical differential operators depend only on the angular trace. -/

open Set Filter Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Spherical derivatives are insensitive to the off-sphere extension.
The proof normalizes a tangent straight line without changing its velocity. -/
theorem angularRotation_eq_of_sphere_eq {f g : R3 → ℝ} {x : R3} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hSphere : ∀ y, ‖y‖ = ‖x‖ → f y = g y) (i j : Fin 3) :
    angularRotation i j f x = angularRotation i j g x := by
  let v : R3 := x i • EuclideanSpace.single j 1 - x j • EuclideanSpace.single i 1
  let L := fun t : ℝ => x + t • v
  let γ := fun t : ℝ => (‖x‖ / ‖L t‖) • L t
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hL : HasDerivAt L v 0 := by
    simpa [L] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hL₀ : L 0 = x := by simp [L]
  have hOrt : ⟪x, v⟫_ℝ = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial]
    ring
  have hNorm : HasDerivAt (fun t : ℝ => ‖L t‖) 0 0 := by
    have hd : HasFDerivAt (fun y : R3 => ‖y‖) (fderiv ℝ norm x) (L 0) := by
      rw [hL₀]
      exact ((contDiffAt_norm (n := 1) ℝ hx).differentiableAt (by simp)).hasFDerivAt
    have H := hd.comp_hasDerivAt 0 hL
    rw [fderiv_norm_apply hx, hOrt, zero_div] at H
    exact H
  have hMul : HasDerivAt (fun t : ℝ => ‖x‖ / ‖L t‖) 0 0 := by
    convert (hasDerivAt_const (0 : ℝ) ‖x‖).div hNorm (by simpa [hL₀] using hr.ne') using 1
    simp
  have hγ : HasDerivAt γ v 0 := by
    convert hMul.smul hL using 1
    simp [hL₀, hr.ne']
  have hγ₀ : γ 0 = x := by simp [γ, hL₀, hr.ne']
  have hN : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ‖L t‖ := by
    exact continuousAt_const.eventually_lt hNorm.continuousAt (by simpa [hL₀] using hr)
  have hEq : (fun t => f (γ t)) =ᶠ[𝓝 0] fun t => g (γ t) := by
    filter_upwards [hN] with t ht
    apply hSphere
    rw [show γ t = (‖x‖ / ‖L t‖) • L t by rfl, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le ht.le)]
    exact div_mul_cancel₀ _ ht.ne'
  have Hf : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by simpa [hγ₀] using hf.hasFDerivAt
  have Hg : HasFDerivAt g (fderiv ℝ g x) (γ 0) := by simpa [hγ₀] using hg.hasFDerivAt
  have Hf' : HasDerivAt (fun t => f (γ t)) (angularRotation i j f x) 0 := by
    have H := Hf.comp_hasDerivAt 0 hγ
    change HasDerivAt (fun t => f (γ t)) (fderiv ℝ f x v) 0 at H
    simpa only [v, angularRotation, partialDeriv, map_sub, map_smul] using H
  have Hg' : HasDerivAt (fun t => g (γ t)) (angularRotation i j g x) 0 := by
    have H := Hg.comp_hasDerivAt 0 hγ
    change HasDerivAt (fun t => g (γ t)) (fderiv ℝ g x v) 0 at H
    simpa only [v, angularRotation, partialDeriv, map_sub, map_smul] using H
  rw [← Hf'.deriv, ← Hg'.deriv]
  exact hEq.deriv_eq

/-- Equal smooth traces on the sphere have the same angular Laplacian. -/
theorem angularLaplacian_eq_of_sphere_eq {U : Set R3} (hU : IsOpen U)
    {f g : R3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {x : R3} (hx : x ≠ 0) (hS : ∀ y, ‖y‖ = ‖x‖ → y ∈ U)
    (hEq : ∀ y, ‖y‖ = ‖x‖ → f y = g y) :
    angularLaplacian f x = angularLaplacian g x := by
  have hD {z : R3 → ℝ} (hz : ContDiffOn ℝ ∞ z U) {y : R3} (hy : y ∈ U) :
      DifferentiableAt ℝ z y := (hz.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hSm {z : R3 → ℝ} (hz : ContDiffOn ℝ ∞ z U) (i j : Fin 3) :
      ContDiffOn ℝ ∞ (angularRotation i j z) U := by
    exact (((EuclideanSpace.proj i).contDiff.contDiffOn).mul
      (contDiffOn_partialDeriv hU hz j)).sub
      (((EuclideanSpace.proj j).contDiff.contDiffOn).mul (contDiffOn_partialDeriv hU hz i))
  unfold angularLaplacian
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply angularRotation_eq_of_sphere_eq hx (hD (hSm hf i j) (hS x rfl))
    (hD (hSm hg i j) (hS x rfl))
  intro y hy
  exact angularRotation_eq_of_sphere_eq (norm_ne_zero_iff.mp
    (hy.trans_ne (norm_ne_zero_iff.mpr hx))) (hD hf (hS y hy)) (hD hg (hS y hy))
    (fun z hz => hEq z (hz.trans hy)) i j

private theorem angularRotation_dilate (f : R3 → ℝ)
    (c : ℝ) (i j : Fin 3) :
    angularRotation i j (fun x => f (c • x)) = fun x => angularRotation i j f (c • x) := by
  funext x
  unfold angularRotation
  simp only [partialDeriv_comp_smul, smul_eq_mul, PiLp.smul_apply]
  ring

theorem angularLaplacian_dilate (f : R3 → ℝ) (c : ℝ) (x : R3) :
    angularLaplacian (fun x => f (c • x)) x = angularLaplacian f (c • x) := by
  unfold angularLaplacian
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [angularRotation_dilate f c i j, angularRotation_dilate (angularRotation i j f) c i j]

/-- Moving spherical data along centered rays transfers its operator
exactly to the actual common radial gauge. -/
theorem carrierGauge_rayExtension {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : R3} (hx : x ≠ 0) {κ p : ℝ} :
    let r := ‖x‖
    let u := r⁻¹ • x
    let F := fun z : R3 => f (‖z‖⁻¹ • z)
    gaugeDrift (fun z => carrierWeight κ p ‖z‖) F x = (1 / r ^ 2) * angularLaplacian f u := by
  intro r u F
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hu : ‖u‖ = 1 := by
    change ‖r⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hX : r • u = x := by
    change r • (r⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hF : ContDiffOn ℝ ∞ F ({0}ᶜ : Set R3) := by
    have hn : ContDiffOn ℝ ∞ (fun z : R3 => ‖z‖) ({0}ᶜ : Set R3) := contDiffOn_norm
    exact hf.comp_contDiffOn ((hn.inv (fun z hz => norm_ne_zero_iff.mpr hz)).smul contDiffOn_id)
  have hD : ContDiff ℝ ∞ (fun z : R3 => f (r⁻¹ • z)) := hf.comp (contDiff_const_smul _)
  have hAng : angularLaplacian F x = angularLaplacian f u := by
    rw [← angularLaplacian_dilate f r⁻¹ x]
    apply angularLaplacian_eq_of_sphere_eq isOpen_compl_singleton hF hD.contDiffOn hx
    · exact fun y hy => norm_ne_zero_iff.mp (hy.trans_ne hr.ne')
    · intro y hy
      change f (‖y‖⁻¹ • y) = f (r⁻¹ • y)
      rw [hy]
  have hLine : (fun s : ℝ => F (s • u)) =ᶠ[𝓝 r] fun _ => f u := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs' : 0 < s := hs
    change f (‖s • u‖⁻¹ • (s • u)) = _
    rw [norm_smul, Real.norm_of_nonneg hs'.le, hu, mul_one, smul_smul,
      inv_mul_cancel₀ hs'.ne', one_smul]
  have H := carrierGauge_polar (κ := κ) (p := p) isOpen_compl_singleton hF hu hr
    (show r • u ∈ ({0}ᶜ : Set R3) by rw [hX]; exact hx)
  rw [hX, hAng, hLine.deriv.deriv_eq, hLine.deriv_eq] at H
  simpa using H

/-- Inverse-radius profiles are purely radial for the same angular
operator, in the actual centered Cartesian coordinates. -/
theorem carrierGauge_radialExtension {D κ p : ℝ} (hD : D ≠ 0)
    {f f' f'' : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {x : R3} (hx : x ≠ 0)
    (h1 : ∀ᶠ t in 𝓝 (D ^ 2 / ‖x‖), HasDerivAt f (f' t) t)
    (h2 : HasDerivAt f' (f'' (D ^ 2 / ‖x‖)) (D ^ 2 / ‖x‖)) :
    let r := ‖x‖
    let Y := D ^ 2 / r
    let F := fun z : R3 => f (D ^ 2 / ‖z‖)
    (r ^ 2 / D ^ 2) * gaugeDrift (fun z => carrierWeight κ p ‖z‖) F x =
      (Y ^ 2 / D ^ 2) * f'' Y + (2 * κ - 2 * p * Y / D ^ 2) * f' Y := by
  intro r Y F
  have hr : 0 < r := norm_pos_iff.mpr hx
  let u : R3 := r⁻¹ • x
  have hu : ‖u‖ = 1 := by
    change ‖r⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hX : r • u = x := by
    change r • (r⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hF : ContDiffOn ℝ ∞ F ({0}ᶜ : Set R3) := by
    have hn : ContDiffOn ℝ ∞ (fun z : R3 => ‖z‖) ({0}ᶜ : Set R3) := contDiffOn_norm
    exact hf.comp (contDiffOn_const.div hn fun z hz => norm_ne_zero_iff.mpr hz) (fun z hz =>
      div_pos (sq_pos_of_ne_zero hD) (norm_pos_iff.mpr hz))
  have hAng : angularLaplacian F x = 0 := by
    have hEq := angularLaplacian_eq_of_sphere_eq isOpen_compl_singleton hF
      (contDiffOn_const (c := F x)) hx (fun y hy => norm_ne_zero_iff.mp (hy.trans_ne hr.ne'))
      (fun y hy => show f (D ^ 2 / ‖y‖) = f (D ^ 2 / ‖x‖) by rw [hy])
    rw [hEq]
    unfold angularLaplacian angularRotation partialDeriv
    simp
  have hRep : (fun s : ℝ => F (s • u)) =ᶠ[𝓝 r] fun s => f (D ^ 2 / s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs' : 0 < s := hs
    change f (D ^ 2 / ‖s • u‖) = _
    rw [norm_smul, Real.norm_of_nonneg hs'.le, hu, mul_one]
  have H := carrierGauge_inverseRadius (κ := κ) (p := p) isOpen_compl_singleton hF hu hD hr
    (show r • u ∈ ({0}ᶜ : Set R3) by rw [hX]; exact hx) hRep h1 h2
  rw [hX, hAng, zero_div] at H
  simpa using H

end MolecularGround.Fractional.ReciprocalCrossing
