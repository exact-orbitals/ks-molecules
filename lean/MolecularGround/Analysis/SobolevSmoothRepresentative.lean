module

public import MolecularGround.Analysis.SchwartzSobolevLimit
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Functions with weak derivatives of all orders are smooth

All derivatives of the smooth approximations converge uniformly. So the limit is smooth.
-/

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ContDiff Convolution Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {u : EuclideanSpace ℝ ι → ℂ}

/-- The partial derivatives along a list of coordinates. -/
def partialWord : List ι → (EuclideanSpace ℝ ι → ℂ) → (EuclideanSpace ℝ ι → ℂ)
  | [], f => f
  | i::w, f => partialDeriv i (partialWord w f)

lemma IsTest.partialWord {f : EuclideanSpace ℝ ι → ℂ} (hf : IsTest f) :
    ∀ w, IsTest (partialWord w f)
  | [] => hf
  | i::w => (IsTest.partialWord hf w).partialDeriv i

/-- The derivatives of the smooth approximations are the smooth approximations of the weak
derivatives. -/
lemma HasSobolevOrder.exists_partialWord_smoothApprox (w : List ι) (k : ℕ)
    (h : HasSobolevOrder (w.length+k) u) :
    ∃ f, HasSobolevOrder k f ∧ ∀ n, partialWord w (smoothApprox u n) = smoothApprox f n := by
  induction w generalizing k with
  | nil => exact ⟨u,by simpa using h,fun _ => rfl⟩
  | cons i w ih =>
    have hh : HasSobolevOrder (w.length+(k+1)) u := by simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    obtain ⟨f,hf,he⟩ := ih (k+1) hh
    obtain ⟨g,hg,hgk⟩ := hf
    refine ⟨g i,hgk i,fun n => ?_⟩
    rw [partialWord,he n]
    exact partialDeriv_convolution_of_weak
      (hη := ⟨(unitBump n).contDiff_normed,(unitBump n).hasCompactSupport_normed⟩) hg i

private def coord (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i 1)

private lemma coord_apply (i : ι) (x : EuclideanSpace ℝ ι) : coord i x = x i := by
  simp [coord,EuclideanSpace.inner_single_left]

private def assembleDerivative (v : ι → ℂ) : EuclideanSpace ℝ ι →L[ℝ] ℂ :=
  ∑ i, (coord i).smulRight (v i)

private lemma assembleDerivative_apply (v : ι → ℂ) (x : EuclideanSpace ℝ ι) :
    assembleDerivative v x = ∑ i, x i • v i := by
  simp [assembleDerivative,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,coord_apply]

private lemma assembleDerivative_fderiv {f : EuclideanSpace ℝ ι → ℂ} (x : EuclideanSpace ℝ ι) :
    fderiv ℝ f x = assembleDerivative (fun i => partialDeriv i f x) := by
  ext y
  rw [assembleDerivative_apply]
  exact fderiv_apply_eq_sum f x y

private lemma assembleDerivative_sub_le (v w : ι → ℂ) :
    ‖assembleDerivative v-assembleDerivative w‖ ≤ ∑ i, ‖v i-w i‖ := by
  have he : assembleDerivative v-assembleDerivative w =
      assembleDerivative (fun i => v i-w i) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply,assembleDerivative_apply,smul_sub,Finset.sum_sub_distrib]
  rw [he,assembleDerivative]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [ContinuousLinearMap.smulRight_apply,norm_smul,coord_apply]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

/-- A function with compact support and weak derivatives of all orders in `L²` is smooth, up to a
null set. -/
theorem exists_smooth_of_all_sobolev_orders (huc : HasCompactSupport u)
    (h : ∀ k, HasSobolevOrder k u) : ∃ U : EuclideanSpace ℝ ι → ℂ,
      ContDiff ℝ ∞ U ∧ U =ᵐ[volume] u := by
  classical
  let m := Fintype.card ι+1
  have hm : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < 4*m := by
    rw [finrank_euclideanSpace]
    dsimp [m]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ (Fintype.card ι:ℝ))]
  have hlimit (w : List ι) : ∃ f',
      Continuous f' ∧ TendstoUniformly (fun k => partialWord w (smoothApprox u k)) f' atTop := by
    obtain ⟨f,hf,he⟩ := (h (w.length+2*m)).exists_partialWord_smoothApprox w (2*m)
    obtain ⟨l,hl⟩ := hf.exists_laplaceChain
    have ht (k : ℕ) : IsTest (smoothApprox f k) := by
      rw [← he k]
      exact (smoothApprox_isTest (h 0).memLp huc k).partialWord w
    obtain ⟨f',hfc,-,hfu⟩ := hl.exists_uniform_smoothApprox_limit hm ht
    exact ⟨f',hfc,by simpa only [he] using hfu⟩
  choose U hUc hU using hlimit
  have hzero : U [] =ᵐ[volume] u := by
    obtain ⟨ψ,hψ,hae⟩ := (smoothApprox_l2Limit (h 0).memLp).exists_subseq
    filter_upwards [hae] with x hx
    have hU0 : Tendsto (fun k => smoothApprox u k x) atTop (𝓝 (U [] x)) :=
      (hU []).tendsto_at x
    exact tendsto_nhds_unique (hU0.comp hψ.tendsto_atTop) hx
  have hD (w : List ι) (x : EuclideanSpace ℝ ι) :
      HasFDerivAt (U w) (assembleDerivative (fun i => U (i::w) x)) x := by
    refine hasFDerivAt_of_tendstoUniformly
      (f := fun k => partialWord w (smoothApprox u k))
      (f' := fun k x => assembleDerivative (fun i => partialWord (i::w) (smoothApprox u k) x))
      (g' := fun x => assembleDerivative (fun i => U (i::w) x)) ?_ ?_
      (fun x => (hU w).tendsto_at x) x
    · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
      have hε' : 0 < ε/(Fintype.card ι+1:ℝ) := by positivity
      have hall : ∀ᶠ k in atTop, ∀ i x,
          dist (U (i::w) x) (partialWord (i::w) (smoothApprox u k) x) <
            ε/(Fintype.card ι+1:ℝ) := by
        have h1 (i : ι) := (Metric.tendstoUniformly_iff.1 (hU (i::w))) _ hε'
        exact Filter.eventually_all.2 h1
      filter_upwards [hall] with k hk x
      rw [dist_eq_norm]
      refine (assembleDerivative_sub_le _ _).trans_lt ?_
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => (by
        simpa [dist_eq_norm] using (hk i x).le :
          ‖U (i::w) x-partialWord (i::w) (smoothApprox u k) x‖ ≤ ε/(Fintype.card ι+1:ℝ))
      refine hsum.trans_lt ?_
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith
    · intro k y
      have ht := (smoothApprox_isTest (h 0).memLp huc k).partialWord w
      have hh := (ht.smooth.differentiable (by simp) y).hasFDerivAt
      rw [assembleDerivative_fderiv] at hh
      exact hh
  have hCD : ∀ n : ℕ, ∀ w : List ι, ContDiff ℝ n (U w) := by
    intro n
    induction n with
    | zero => intro w; exact contDiff_zero.2 (hUc w)
    | succ n ih =>
      intro w
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hD w x).differentiableAt,by simp,?_⟩
      have he : fderiv ℝ (U w) = fun x => assembleDerivative (fun i => U (i::w) x) :=
        funext fun x => (hD w x).fderiv
      rw [he]
      simp only [assembleDerivative]
      have hsum (s : Finset ι) : ContDiff ℝ (↑n) (fun x =>
          ∑ i ∈ s, (coord i).smulRight (U (i::w) x)) := by
        induction s using Finset.induction_on with
        | empty => simpa using (contDiff_const : ContDiff ℝ (↑n) (fun _ : EuclideanSpace ℝ ι =>
            (0 : EuclideanSpace ℝ ι →L[ℝ] ℂ)))
        | insert i s hi ihs =>
          simp only [Finset.sum_insert hi]
          exact ((ContinuousLinearMap.smulRightL ℝ _ _ (coord i)).contDiff.comp (ih (i::w))).add ihs
      exact hsum Finset.univ
  exact ⟨U [],contDiff_infty.2 (fun n => hCD n []),hzero⟩

end MolecularGround
