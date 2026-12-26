module

public import MolecularGround.Analysis.QuantitativeInteriorCutoff

/-!
# An interior estimate for the first derivatives

The gap between the two sets is at most one. The constant depends only on the dimension.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `L²` norm on a set. -/
def l2NormOn (S : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℂ) : ℝ :=
  (eLpNorm f 2 (volume.restrict S)).toReal

lemma l2NormOn_nonneg (S : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℂ) :
    0 ≤ l2NormOn S f := ENNReal.toReal_nonneg

lemma l2NormOn_sq {S : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℂ}
    (hf : MemLp f 2 (volume.restrict S)) :
    l2NormOn S f ^ 2 = ∫ x in S, ‖f x‖ ^ 2 := toReal_eLpNorm_sq hf

/-- The first derivatives in a ball are bounded by the function and its Laplacian in a larger
ball. -/
theorem exists_interior_gradient_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (z : EuclideanSpace ℝ ι) (r R : ℝ), 0 ≤ r → r < R → R-r ≤ 1 →
      ∀ f : EuclideanSpace ℝ ι → ℂ, IsTest f → ∀ i : ι,
        l2NormOn (ball z r) (partialDeriv i f) ≤ A/(R-r) *
          (l2NormOn (ball z R) f + l2NormOn (ball z R) (Δ f)) := by
  obtain ⟨K,hK,hcut⟩ := exists_quantitative_ball_cutoff (ι := ι)
  refine ⟨K+1,by linarith,fun z r R hr hR hgap f hf i => ?_⟩
  obtain ⟨a,ha,has,ha1,haone,hader⟩ := hcut z r R hr hR
  have hg := hf.hasH1Gradient
  have hl := hf.hasH2Laplacian_of_compact
  have hw : HasWeakLaplacianIn (ball z R) f (Δ f) := fun η hη _ => hl.weak η hη
  have hE := hg.local_caccioppoli hl.memLp_laplacian hw isOpen_ball ha has hader ha1
  have hsub (x : EuclideanSpace ℝ ι) (hx : x ∈ ball z r) :
      mulGradient a f (fun j => partialDeriv j f) i x = partialDeriv i f x := by
    have h0 : a x = 1 := haone x (ball_subset_closedBall hx)
    have hder : partialDeriv i a x = 0 := partialDeriv_eq_zero_of_eq_one isOpen_ball
      (fun y hy => haone y (ball_subset_closedBall hy)) hx i
    simp [mulGradient,h0,hder]
  have hgrad : MemLp (mulGradient a f (fun j => partialDeriv j f) i) 2 volume :=
    (hg.mul ha.isBoundedSmooth_of_compact).memLp_gradient i
  have hI : (∫ x in ball z r, ‖partialDeriv i f x‖^2) ≤
      ∑ j, ∫ x, ‖mulGradient a f (fun j => partialDeriv j f) j x‖ ^ 2 := by
    have he : (∫ x in ball z r, ‖partialDeriv i f x‖^2) =
        ∫ x in ball z r, ‖mulGradient a f (fun j => partialDeriv j f) i x‖^2 :=
      setIntegral_congr_fun measurableSet_ball (fun x hx => by rw [hsub x hx])
    rw [he]
    exact (setIntegral_le_integral (hgrad.integrable_norm_pow two_ne_zero)
      (ae_of_all _ fun x => sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun j =>
        ∫ x, ‖mulGradient a f (fun j => partialDeriv j f) j x‖^2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i))
  have h := hI.trans hE
  rw [← l2NormOn_sq ((hg.memLp_gradient i).restrict _),
      ← l2NormOn_sq (hg.memLp.restrict _),← l2NormOn_sq (hl.memLp_laplacian.restrict _)] at h
  let U := l2NormOn (ball z R) f
  let L := l2NormOn (ball z R) (Δ f)
  have hU := l2NormOn_nonneg (ball z R) f
  have hL := l2NormOn_nonneg (ball z R) (Δ f)
  have hδ : 0 < R-r := sub_pos.2 hR
  have hk : K/(R-r) + 1 ≤ (K+1)/(R-r) := by
    have hunit : (1:ℝ) ≤ 1/(R-r) := (le_div_iff₀ hδ).2 (by linarith)
    rw [add_div]
    linarith
  have hKdiv : 0 ≤ K/(R-r) := div_nonneg hK hδ.le
  have h1 : (K/(R-r))^2+1/2 ≤ ((K+1)/(R-r))^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ K/(R-r)+1) hk 2
    nlinarith
  have h2 : (1/2:ℝ) ≤ ((K+1)/(R-r))^2 := by
    nlinarith
  have hB0 : 0 ≤ (K+1)/(R-r) := by positivity
  refine (sq_le_sq₀ (l2NormOn_nonneg _ _) (mul_nonneg hB0 (add_nonneg hU hL))).1 ?_
  rw [mul_pow]
  have h3 := add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg U))
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg L))
  have h4 : ((K+1)/(R-r))^2*(U^2+L^2) ≤ ((K+1)/(R-r))^2*(U+L)^2 := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [mul_nonneg hU hL]
  have h5 := h.trans h3
  nlinarith [h4]
  
end MolecularGround
