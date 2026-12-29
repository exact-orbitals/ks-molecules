module

public import MolecularGround.Fractional.TrimerStatements
public import MolecularGround.Analysis.Products
public import MolecularGround.Analysis.RealTestForms

/-! Local differential identities for the tagged carrier and its ionic projection. -/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem laplacian_sum_at {f : R3 → H} {x : R3} (hf : ContDiffAt ℝ ∞ f x) :
    Δ f x = ∑ i, partialDeriv i (partialDeriv i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold partialDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const _), iteratedFDeriv_two_apply]
  simp

private theorem differentiableAt_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set R3} (hU : IsOpen U) {f : R3 → F} (hf : ContDiffOn ℝ ∞ f U)
    {y : R3} (hy : y ∈ U) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)

private theorem laplacian_smul_on {U : Set R3} (hU : IsOpen U) {x : R3} (hx : x ∈ U)
    {w : R3 → ℝ} {u : R3 → H} (hw : ContDiffOn ℝ ∞ w U) (hu : ContDiffOn ℝ ∞ u U) :
    Δ (fun y => w y • u y) x =
      w x • Δ u x + (2 : ℝ) • ∑ i, partialDeriv i w x • partialDeriv i u x + Δ w x • u x := by
  have hwu : ContDiffOn ℝ ∞ (fun y => w y • u y) U := hw.smul hu
  rw [laplacian_sum_at (hwu.contDiffAt (hU.mem_nhds hx)),
    laplacian_sum_at (hu.contDiffAt (hU.mem_nhds hx)), laplacian_sum_at (hw.contDiffAt (hU.mem_nhds hx)),
    Finset.smul_sum, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : partialDeriv i (fun y => w y • u y) =ᶠ[𝓝 x]
      fun y => w y • partialDeriv i u y + partialDeriv i w y • u y :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono fun _ hy => partialDeriv_smul (differentiableAt_on hU hw hy) (differentiableAt_on hU hu hy) i
  have ha := contDiffOn_partialDeriv hU hw i
  have hb := contDiffOn_partialDeriv hU hu i
  rw [show partialDeriv i (partialDeriv i (fun y => w y • u y)) x =
      partialDeriv i (fun y => w y • partialDeriv i u y + partialDeriv i w y • u y) x from
    congrArg (fun L : R3 →L[ℝ] H => L (EuclideanSpace.single i 1)) h₁.fderiv_eq]
  rw [partialDeriv_add (f := fun y => w y • partialDeriv i u y)
    (g := fun y => partialDeriv i w y • u y) (differentiableAt_on hU (hw.smul hb) hx) (differentiableAt_on hU (ha.smul hu) hx),
    partialDeriv_smul (differentiableAt_on hU hw hx) (differentiableAt_on hU hb hx), partialDeriv_smul (differentiableAt_on hU ha hx) (differentiableAt_on hU hu hx),
    two_smul]
  abel

/-- The scalar or Hilbert-valued operator obtained in the common radial gauge. -/
def gaugeDrift (w : R3 → ℝ) (u : R3 → H) (x : R3) : H :=
  Δ u x + (2 : ℝ) • ∑ i, (partialDeriv i w x / w x) • partialDeriv i u x

/-- Exact common-gauge identity at a point in the smooth patch. -/
theorem tagged_gauge_conjugation {U : Set R3} (hU : IsOpen U) {x : R3} (hx : x ∈ U)
    {w : R3 → ℝ} {u : R3 → H} (hw : ContDiffOn ℝ ∞ w U) (hu : ContDiffOn ℝ ∞ u U)
    (hwx : w x ≠ 0) :
    (w x)⁻¹ • Δ (fun y => w y • u y) x =
      gaugeDrift w u x + (Δ w x / w x) • u x := by
  rw [laplacian_smul_on hU hx hw hu, smul_add, smul_add, smul_smul,
    inv_mul_cancel₀ hwx, one_smul, gaugeDrift, smul_comm ((w x)⁻¹) (2 : ℝ),
    Finset.smul_sum, smul_smul]
  congr 1
  · apply congrArg (fun y : H => Δ u x + (2 : ℝ) • y)
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul, div_eq_mul_inv, mul_comm]
  · rw [div_eq_mul_inv, mul_comm]

/-- Continuous linear projections commute with the locally smooth tagged
equation before any estimate is imposed on the projected source. -/
theorem gaugeDrift_project {U : Set R3} (hU : IsOpen U) {x : R3} (hx : x ∈ U)
    {w : R3 → ℝ} {u : R3 → H} (hu : ContDiffOn ℝ ∞ u U) (P : H →L[ℝ] ℝ) :
    gaugeDrift w (P ∘ u) x = P (gaugeDrift w u x) := by
  have hP : ContDiffOn ℝ ∞ (P ∘ u) U := P.contDiff.comp_contDiffOn hu
  have hD (f : R3 → H) (hf : ContDiffOn ℝ ∞ f U) {y : R3} (hy : y ∈ U) :
      DifferentiableAt ℝ f y :=
    (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have h₁ (i : Fin 3) :
      partialDeriv i (P ∘ u) =ᶠ[𝓝 x] P ∘ partialDeriv i u :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono fun y hy => partialDeriv_clm P (hD u hu hy) i
  have h₂ (i : Fin 3) :
      partialDeriv i (partialDeriv i (P ∘ u)) x = P (partialDeriv i (partialDeriv i u) x) := by
    exact (congrArg (fun L : R3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (h₁ i).fderiv_eq).trans
      (partialDeriv_clm P (hD _ (contDiffOn_partialDeriv hU hu i) hx) i)
  unfold gaugeDrift
  rw [laplacian_sum_at (hP.contDiffAt (hU.mem_nhds hx)),
    laplacian_sum_at (hu.contDiffAt (hU.mem_nhds hx)), map_add, map_smul, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => h₂ i
  · rw [map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact congrArg ((partialDeriv i w x / w x) • ·) ((h₁ i).eq_of_nhds)

/-- The local common-gauge inequality for the positive odd orbital at
zero energy. The density amplitude and orbital are from the same potential. -/
theorem oddRatio_gauge_nonpos {U : Set R3} (hU : IsOpen U) {x : R3} (hx : x ∈ U)
    {A h : R3 → ℝ} (hA : ContDiffOn ℝ ∞ A U) (hh : ContDiffOn ℝ ∞ h U)
    (ha : ∀ y ∈ U, 0 < A y) (hhx : 0 ≤ h x) {v : ℝ}
    (hPhys : 2 * v * A x ≤ Δ A x) (hOdd : Δ h x = 2 * v * h x) :
    gaugeDrift A (fun y => h y / A y) x ≤ 0 := by
  have hem : (fun y => A y • (h y / A y)) =ᶠ[𝓝 x] h := by
    filter_upwards [hU.mem_nhds hx] with y hy
    change A y * (h y / A y) = h y
    field_simp [(ha y hy).ne']
  have hRatio : ContDiffOn ℝ ∞ (fun y => h y / A y) U :=
    hh.div hA fun y hy => (ha y hy).ne'
  have hEq := tagged_gauge_conjugation hU hx hA hRatio (ha x hx).ne'
  rw [(InnerProductSpace.laplacian_congr_nhds hem).eq_of_nhds, hOdd, smul_eq_mul, smul_eq_mul] at hEq
  have hBound := mul_le_mul_of_nonneg_right hPhys (div_nonneg hhx (ha x hx).le)
  have hident : (2 * v * A x) * (h x / A x) = 2 * v * h x := by
    field_simp [(ha x hx).ne']
  rw [hident] at hBound
  have hle := mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr (ha x hx).le)
  rw [show (A x)⁻¹ * (Δ A x * (h x / A x)) = (Δ A x / A x) * (h x / A x) by
    rw [div_eq_mul_inv]; ring] at hle
  linarith only [hEq, hle]

/-- Combining a tagged equation with a spectator form lower bound gives
the gauge radial defect without differentiating the projected channel
or dividing by its value. -/
theorem tagged_gauge_pairing_lower {U : Set R3} (hU : IsOpen U) {x : R3} (hx : x ∈ U)
    {w : R3 → ℝ} {u : R3 → H} (hw : ContDiffOn ℝ ∞ w U) (hu : ContDiffOn ℝ ∞ u U)
    (hwx : w x ≠ 0) {q : H} {emin : ℝ}
    (htag : Δ (fun y => w y • u y) x = (2 * w x) • q)
    (hsector : emin * ‖u x‖ ^ 2 ≤ ⟪u x, q⟫_ℝ) :
    (2 * emin - Δ w x / w x) * ‖u x‖ ^ 2 ≤ ⟪u x, gaugeDrift w u x⟫_ℝ := by
  have hEq := tagged_gauge_conjugation hU hx hw hu hwx
  rw [htag, smul_smul, show (w x)⁻¹ * (2 * w x) = 2 by field_simp] at hEq
  have hpair := congrArg (fun y => ⟪u x, y⟫_ℝ) hEq
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hpair
  linarith only [hpair, mul_le_mul_of_nonneg_left hsector (show 0 ≤ (2 : ℝ) by norm_num)]

/-- The true-ion scalar projection of the tagged equation. The projected
source remains signed and uses the same linear projection throughout. -/
theorem projected_tagged_equation {U : Set R3} (hU : IsOpen U) {x : R3} (hx : x ∈ U)
    {w : R3 → ℝ} {u : R3 → H} (hw : ContDiffOn ℝ ∞ w U) (hu : ContDiffOn ℝ ∞ u U)
    (hwx : w x ≠ 0) (P : H →L[ℝ] ℝ) {q : H} {J source : ℝ}
    (htag : Δ (fun y => w y • u y) x = (2 * w x) • q)
    (hproject : P q = J * P (u x) + source) :
    gaugeDrift w (P ∘ u) x = (2 * J - Δ w x / w x) * P (u x) + 2 * source := by
  have hEq := tagged_gauge_conjugation hU hx hw hu hwx
  rw [htag, smul_smul, show (w x)⁻¹ * (2 * w x) = 2 by field_simp] at hEq
  have hp := congrArg P hEq
  simp only [map_smul, map_add, smul_eq_mul, hproject] at hp
  rw [gaugeDrift_project hU hx hu P]
  linarith only [hp]

end MolecularGround.Fractional.ReciprocalCrossing
