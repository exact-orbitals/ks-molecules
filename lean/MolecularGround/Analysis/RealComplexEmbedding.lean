module

public import MolecularGround.Analysis.AnalyticCoefficientBounds
public import MolecularGround.Analysis.PartialDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Real points in the complex space

The embedding of the real points is a linear isometry. The partial derivatives of the restriction
of a holomorphic function are the restrictions of its complex partial derivatives.
-/

open Metric
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι]

/-- A real point as a complex point. -/
def realEmbed : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℂ))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
    simp

@[simp] lemma realEmbed_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    realEmbed x i = (x i : ℂ) := rfl

lemma realEmbed_dist (x y : EuclideanSpace ℝ ι) : dist (realEmbed x) (realEmbed y) = dist x y :=
  realEmbed.isometry.dist_eq x y

lemma realEmbed_ball {x z : EuclideanSpace ℝ ι} {s : ℝ} (hx : x ∈ ball z s) :
    realEmbed x ∈ ball (realEmbed z) s := by
  simpa only [mem_ball,realEmbed_dist] using hx

@[simp] lemma realEmbed_single [DecidableEq ι] (i : ι) :
    realEmbed (EuclideanSpace.single i (1:ℝ)) = EuclideanSpace.single i (1:ℂ) := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [EuclideanSpace.single,h]

/-- The derivatives of the restriction to the real points are bounded by the complex derivatives. -/
lemma norm_real_restriction_iteratedFDeriv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {f : EuclideanSpace ℂ ι → F} {c : EuclideanSpace ℂ ι} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball c R)) {x : EuclideanSpace ℝ ι} (hx : realEmbed x ∈ ball c R)
    (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun x => f (realEmbed x)) x‖ ≤ ‖iteratedFDeriv ℂ n f (realEmbed x)‖ := by
  let L := (realEmbed : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℂ ι).toContinuousLinearMap
  let S := ball c R
  let T := L ⁻¹' S
  have hS : IsOpen S := isOpen_ball
  have hT : IsOpen T := hS.preimage L.continuous
  have hCD : ContDiffOn ℝ (↑n) f S :=
    (hf.contDiffOn hS.uniqueDiffOn : ContDiffOn ℂ (↑n) f S).restrict_scalars ℝ
  have hCD' : ContDiffOn ℝ (↑n) (f ∘ L) T := hCD.comp L.contDiff.contDiffOn (fun _ hy => hy)
  have hxL : L x ∈ S := hx
  have hWithin := L.iteratedFDerivWithin_comp_right hCD hS.uniqueDiffOn hT.uniqueDiffOn
    (x := x) hx (i := n) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hT.uniqueDiffOn
      (hCD'.contDiffAt (hT.mem_nhds hx)) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn
      (hCD.contDiffAt (hS.mem_nhds hxL)) hxL] at hWithin
  have hrestrict := ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
    ((hf _ hxL).contDiffAt : ContDiffAt ℂ (↑n) f (L x))
  change (iteratedFDeriv ℂ n f (L x)).restrictScalars ℝ =
    iteratedFDeriv ℝ n f (L x) at hrestrict
  change ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℂ n f (L x)‖
  rw [hWithin, ← hrestrict]
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
  change ‖iteratedFDeriv ℂ n f (realEmbed x) (fun i => realEmbed (m i))‖ ≤
    ‖iteratedFDeriv ℂ n f (realEmbed x)‖ * ∏ i, ‖m i‖
  simpa only [LinearIsometry.norm_map] using
    (iteratedFDeriv ℂ n f (realEmbed x)).le_opNorm (fun i => realEmbed (m i))

end MolecularGround
