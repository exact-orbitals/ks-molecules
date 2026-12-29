module

public import MolecularGround.Fractional.TrimerScalarBoundary
import all MolecularGround.Fractional.TrimerNeutralExteriorComparison

/-! Transfer of local and far weak scalar inequalities to the common nearest-site distance. -/

open MeasureTheory Filter Set Topology Real
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {D κ : ℝ} (g : EquilateralTrimer D)

lemma weak_to_positive_laplacian {ρ V : R3 → ℝ} {Ω : Set R3}
    (ho : IsOpen Ω) (hc : Continuous ρ) (hs : ContDiffOn ℝ ∞ ρ (range g.molecule.position)ᶜ)
    (hd : ∀ x ∈ Ω, 0 < siteDistance g x) (hv : ContinuousOn V Ω)
    (hw : ∀ η : R3 → ℝ, IsTest η → tsupport η ⊆ Ω → (∀ x, 0 ≤ η x) →
      (∫ y, 2 * V y * √(ρ y) * η y) ≤ ∫ y, Δ η y * √(ρ y))
    (x : R3) (hx : x ∈ Ω) (hp : 0 < √(ρ x)) :
    ContDiffAt ℝ 2 (fun y => √(ρ y)) x ∧ 2 * V x * √(ρ x) ≤ Δ (fun y => √(ρ y)) x := by
  let U := Ω ∩ {y | 0 < √(ρ y)}
  have hu : IsOpen U := ho.inter (isOpen_lt continuous_const (continuous_sqrt.comp hc))
  have hoff : Ω ⊆ (range g.molecule.position)ᶜ := by
    rintro y hy ⟨i,rfl⟩
    have h := (hd _ hy).trans_le (siteDistance_le g _ i)
    change 0 < ‖g.position i - g.position i‖ at h
    simp at h
  have hr : ContDiffOn ℝ ∞ (fun y => √(ρ y)) U :=
    (hs.mono (inter_subset_left.trans hoff)).sqrt (fun _ hy => (sqrt_pos.mp hy.2).ne')
  have hxu : x ∈ U := ⟨hx,hp⟩
  exact ⟨(hr.contDiffAt (hu.mem_nhds hxu)).of_le (by simp),
    pointwise_of_weak_laplacian_lower hu hr (hv.mono inter_subset_left)
      (fun η he ht => hw η he (ht.trans inter_subset_left)) x hxu⟩

lemma siteDistance_radius (hg : ∀ i, ‖g.position i‖ ≤ D) (x : R3) :
    siteDistance g x ≤ ‖x‖ + D ∧ ‖x‖ ≤ siteDistance g x + D := by
  obtain ⟨i,hi⟩ := siteDistance_eq g x
  rw [← hi]
  exact ⟨(norm_sub_le _ _).trans (by linarith [hg i]),
    (norm_le_norm_sub_add _ _).trans (by linarith [hg i])⟩

lemma far_floor_compare {E I r d : ℝ} (hE : 0 ≤ E) (hD : 0 < D)
    (hr : D ≤ r) (hd : 0 < d) (hu : d ≤ r+D) :
    I-1/d-((2+4*E)*D)/d^2 ≤ I-1/r-(E*D)/r^2 := by
  have hr' := hD.trans_le hr
  have hd' : d ≤ 2*r := by linarith
  have h1 : 1/r - 1/d ≤ 2*D/d^2 := by
    rw [div_sub_div _ _ hr'.ne' hd.ne',div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (d-r)*d ≤ 2*D*r := by
      linarith [mul_le_mul_of_nonneg_right (show d-r ≤ D by linarith) hd.le,
        mul_le_mul_of_nonneg_left hd' hD.le]
    linarith only [mul_le_mul_of_nonneg_right h hd.le]
  have h2 : E*D/r^2 ≤ 4*E*D/d^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd' 2)
      (show 0 ≤ E*D by positivity)]
  rw [show (2+4*E)*D/d^2 = 2*D/d^2 + 4*E*D/d^2 by ring]
  linarith only [h1,h2]

end MolecularGround.Fractional.ReciprocalCrossing
