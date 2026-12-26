module
public import MolecularGround.Analysis.JointLaurentMultiplier
open Filter Topology Metric
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The radial multiplier's radius bound is uniform over all weight
functions with one finite bound. -/
theorem jointRadialMultiplier_radius_ge_half (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    {r : NNReal} (hr : (r:ENNReal)<p.radius)
    (w : ℕ→ℝ) {M : ℝ} (hM : 0≤M) (hw : ∀ k,|w k|≤M) :
    ((r/2:NNReal):ENNReal)≤(jointRadialMultiplier p w).radius := by
  obtain ⟨C,hC,hpC⟩ := p.norm_mul_pow_le_of_lt_radius hr
  apply (jointRadialMultiplier p w).le_radius_of_bound (M*C)
  intro n
  calc
    _ ≤ ((2:ℝ)^n*M*‖p n‖)*((r/2:NNReal):ℝ)^n :=
      mul_le_mul_of_nonneg_right (jointRadialMultiplier_norm p w hM hw n) (by positivity)
    _ = M*(‖p n‖*(r:ℝ)^n) := by
      have he : 2*((r/2:NNReal):ℝ)=r := by push_cast; ring
      rw [show (2:ℝ)^n*M*‖p n‖*((r/2:NNReal):ℝ)^n=
        M*(‖p n‖*((2:ℝ)*((r/2:NNReal):ℝ))^n) by rw [mul_pow]; ring,he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hpC n) hM
end MolecularGround
