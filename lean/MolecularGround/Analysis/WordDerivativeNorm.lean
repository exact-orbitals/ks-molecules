module
public import MolecularGround.Analysis.RealComplexEmbedding
public import MolecularGround.Analysis.LocalWordEquation
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def wordVectors (w : List ι) : Fin w.length → EuclideanSpace ℝ ι :=
  fun j => EuclideanSpace.single (w.get j) 1

lemma wordVectors_norm (w : List ι) (j : Fin w.length) : ‖wordVectors w j‖ = 1 := by
  simp [wordVectors,EuclideanSpace.single,PiLp.norm_single]

lemma wordVectors_cons_zero (i : ι) (w : List ι) :
    wordVectors (i::w) 0 = EuclideanSpace.single i 1 := by simp [wordVectors]

lemma wordVectors_cons_tail (i : ι) (w : List ι) :
    Fin.tail (wordVectors (i::w)) = wordVectors w := by
  funext j
  simp [wordVectors,Fin.tail]

lemma partialWord_eq_iteratedFDeriv {f : EuclideanSpace ℝ ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (w : List ι) (x : EuclideanSpace ℝ ι) :
    partialWord w f x = iteratedFDeriv ℝ w.length f x (wordVectors w) := by
  induction w generalizing x with
  | nil => exact (iteratedFDeriv_zero_apply _).symm
  | cons i w ih =>
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => EuclideanSpace ℝ ι) ℂ (wordVectors w)
    have he : partialWord w f = L ∘ iteratedFDeriv ℝ w.length f := funext ih
    rw [partialWord,partialDeriv,he]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) x :=
      ((hf.iteratedFDeriv_right (m:=∞) (by simp)).differentiable (by simp)) x
    rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    change _ = iteratedFDeriv ℝ (w.length+1) f x (wordVectors (i::w))
    rw [iteratedFDeriv_succ_apply_left,wordVectors_cons_zero,wordVectors_cons_tail]
    rfl

lemma partialWord_norm_le_iteratedFDeriv {f : EuclideanSpace ℝ ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (w : List ι) (x : EuclideanSpace ℝ ι) :
    ‖partialWord w f x‖ ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  rw [partialWord_eq_iteratedFDeriv hf]
  simpa only [wordVectors_norm,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ w.length f x).le_opNorm (wordVectors w)

lemma iteratedFDeriv_eqOn {f g : EuclideanSpace ℝ ι → ℂ}
    {S : Set (EuclideanSpace ℝ ι)} (hS : IsOpen S)
    (heq : Set.EqOn f g S) (n : ℕ) :
    Set.EqOn (iteratedFDeriv ℝ n f) (iteratedFDeriv ℝ n g) S := by
  induction n with
  | zero =>
    intro x hx
    ext v
    simp only [iteratedFDeriv_zero_apply,heq hx]
  | succ n ih =>
    intro x hx
    have he : iteratedFDeriv ℝ n f =ᶠ[𝓝 x] iteratedFDeriv ℝ n g := by
      filter_upwards [hS.mem_nhds hx] with y hy using ih hy
    rw [iteratedFDeriv_succ_eq_comp_left,iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,Function.comp_apply,he.fderiv_eq]

lemma word_of_analytic_coefficient {W : EuclideanSpace ℂ ι → ℂ}
    {f : EuclideanSpace ℝ ι → ℂ} {z : EuclideanSpace ℝ ι} {M R r : ℝ}
    (hW : AnalyticOnNhd ℂ W (ball (realEmbed z) R))
    (hM : ∀ y ∈ ball (realEmbed z) R, ‖W y‖ ≤ M) (hM0 : 0 ≤ M) (hr : r < R)
    (hf : ContDiff ℝ ∞ f)
    (heq : Set.EqOn f (fun x => W (realEmbed x)) (ball z r))
    (w : List ι) (x : EuclideanSpace ℝ ι) (hx : x ∈ ball z r) :
    ‖partialWord w f x‖ ≤ M*(Real.exp 1/(R-r))^w.length*(w.length.factorial:ℝ) := by
  have h1 := partialWord_norm_le_iteratedFDeriv hf w x
  rw [iteratedFDeriv_eqOn isOpen_ball heq w.length hx] at h1
  have h2 := norm_real_restriction_iteratedFDeriv_le hW
    (realEmbed_ball (ball_subset_ball hr.le hx)) w.length
  have h3 := analytic_iteratedFDeriv_factorial_le hW hM hM0 hr (realEmbed_ball hx) w.length
  exact (h1.trans (h2.trans h3)).trans_eq (by ring)

end MolecularGround
