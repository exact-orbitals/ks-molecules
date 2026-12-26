module
public import MolecularGround.Analysis.ContinuumMomentDisk
open MeasureTheory Filter Set Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumMomentTransform_eq_on_disk (q₀ q₁ w₀ w₁ : ℝ → ℂ) (R : ℝ) (hR : 0<R)
    (hq₀ : ContinuousOn q₀ (Ici R)) (hq₁ : ContinuousOn q₁ (Ici R))
    (hRad₀ : ∀ r≥R,‖q₀ r‖=r) (hRad₁ : ∀ r≥R,‖q₁ r‖=r)
    (hw₀ : MemLp w₀ 2 (volume.restrict (Ioi R))) (hw₁ : MemLp w₁ 2 (volume.restrict (Ioi R)))
    (hMom : ∀ m : ℕ,0 < m → (∫ r in Ioi R,w₀ r/q₀ r^m)=(∫ r in Ioi R,w₁ r/q₁ r^m)) :
    EqOn (continuumMomentTransform q₀ w₀ R) (continuumMomentTransform q₁ w₁ R) (ball 0 R) := by
  intro z hz
  have hz' : ‖z‖<R := by simpa [mem_ball,dist_zero_right] using hz
  let α := ‖z‖/R
  let C := (1-α)⁻¹*((∫ r in Ioi R,‖w₀ r‖/r)+(∫ r in Ioi R,‖w₁ r‖/r))
  have hα : 0≤α := by unfold α;positivity
  have hα1 : α<1 := (div_lt_one hR).2 hz'
  have hbound (n : ℕ) : ‖continuumMomentTransform q₀ w₀ R z-continuumMomentTransform q₁ w₁ R z‖≤α^n*C := by
    have h₀ := continuumMoment_truncation_bound q₀ w₀ R hR hq₀ hRad₀ hw₀ z hz' n
    have h₁ := continuumMoment_truncation_bound q₁ w₁ R hR hq₁ hRad₁ hw₁ z hz' n
    let S := ∑ k∈Finset.range n,z^k*(∫ r in Ioi R,w₀ r/q₀ r^(k+1))
    have he : (∑ k∈Finset.range n,z^k*(∫ r in Ioi R,w₁ r/q₁ r^(k+1)))=S := by
      unfold S
      apply Finset.sum_congr rfl
      intro k _
      rw [←hMom (k+1) (by omega)]
    rw [he] at h₁
    change ‖continuumMomentTransform q₀ w₀ R z-S‖ ≤ α^n*(1-α)⁻¹*(∫ r in Ioi R,‖w₀ r‖/r) at h₀
    change ‖continuumMomentTransform q₁ w₁ R z-S‖ ≤ α^n*(1-α)⁻¹*(∫ r in Ioi R,‖w₁ r‖/r) at h₁
    calc
      _ = ‖(continuumMomentTransform q₀ w₀ R z-S)-(continuumMomentTransform q₁ w₁ R z-S)‖ := by congr 1;ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h₀ h₁
      _ = α^n*C := by unfold C;ring
  have ht : Tendsto (fun n : ℕ=>α^n*C) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hα hα1).mul_const C
    simpa only [zero_mul] using h
  have hn := ge_of_tendsto ht (Eventually.of_forall hbound)
  have he : ‖continuumMomentTransform q₀ w₀ R z-continuumMomentTransform q₁ w₁ R z‖=0 := le_antisymm hn (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

end MolecularGround
