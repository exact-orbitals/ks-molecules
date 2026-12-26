module

public import MolecularGround.Analysis.ContinuumThresholdPairing

open Filter
open scoped Topology

@[expose] public noncomputable section
namespace MolecularGround

/-- Two-limit principle for the direct H¹ threshold pairing. Fix the
comparison resolvent energy first, then send the violating energy and
source residual to zero; only afterward move the comparison energy to zero.
This covers both uniformly bounded j≥1 and scaled j=0 comparisons. -/
theorem continuumThresholdPairing_twoLimits (a E z : ℕ → ℂ) (r A B : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hE : Tendsto E atTop (𝓝 0))
    (hA : ∀ m,0≤A m) (hB : ∀ m,0≤B m)
    (hsmall : Tendsto (fun m => B m*‖z m‖) atTop (𝓝 0))
    (h : ∀ n m,‖a n‖≤A m*r n+B m*‖E n-z m‖) :
    Tendsto a atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Eventually.of_forall (fun n => hx.trans_le (norm_nonneg _))
  · intro ε hε
    have hm : ∀ᶠ m in atTop,B m*‖z m‖<ε/2 := (tendsto_order.1 hsmall).2 _ (by linarith)
    obtain ⟨m,hm⟩ := hm.exists
    have hE' : Tendsto (fun n => ‖E n-z m‖) atTop (𝓝 ‖z m‖) := by
      simpa only [zero_sub,norm_neg] using (hE.sub tendsto_const_nhds).norm
    have ht : Tendsto (fun n => A m*r n+B m*‖E n-z m‖) atTop (𝓝 (B m*‖z m‖)) := by
      simpa using (hr.const_mul (A m)).add (hE'.const_mul (B m))
    have he := (tendsto_order.1 ht).2 ε (hm.trans (by linarith))
    filter_upwards [he] with n hn
    exact (h n m).trans_lt hn

end MolecularGround
