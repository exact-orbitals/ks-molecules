module

public import MolecularGround.Analysis.LocalElliptic

/-!
# Initial Sobolev regularity of distributional solutions

A weak equation on a ball with only L² data implies H¹ after cutting off in a smaller ball.
Mollification preserves the equation on the smaller ball, and Caccioppoli on differences makes
the cutoffs of the mollified functions Cauchy in H¹.
-/

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal Laplacian Convolution

@[expose] public noncomputable section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F]
  {u l : EuclideanSpace ℝ ι → F}

private lemma diff_sq_le {a b c : F} : ‖a-b‖ ^ 2 ≤ 2 * (‖a-c‖ ^ 2 + ‖b-c‖ ^ 2) := by
  have hh := norm_sub_le (a-c) (b-c)
  rw [sub_sub_sub_cancel_right] at hh
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hh 2, sq_nonneg (‖a-c‖-‖b-c‖)]

private lemma integral_diff_sq_le (v : ℕ → EuclideanSpace ℝ ι → F) (z : EuclideanSpace ℝ ι → F)
    (hv : ∀ k, MemLp (v k) 2 volume) (hz : MemLp z 2 volume) (j k : ℕ) :
    (∫ x, ‖v j x-v k x‖ ^ 2) ≤ 2 * ((∫ x, ‖v j x-z x‖ ^ 2) + ∫ x, ‖v k x-z x‖ ^ 2) := by
  have h1 := ((hv j).sub hz).integrable_norm_pow two_ne_zero
  have h2 := ((hv k).sub hz).integrable_norm_pow two_ne_zero
  refine (integral_mono (((hv j).sub (hv k)).integrable_norm_pow two_ne_zero)
    ((h1.add h2).const_mul 2) fun x => diff_sq_le).trans (le_of_eq ?_)
  rw [integral_const_mul]
  congr 1
  exact integral_add h1 h2

/-- Local recovery of H¹ for compactly supported L² data which solve a distributional equation
on a ball. An arbitrary local L² solution is handled by extension by zero outside this ball. -/
theorem exists_cutoff_hasH1_of_weak_ball (hu : MemLp u 2 volume) (huc : HasCompactSupport u)
    (hl : MemLp l 2 volume) {z : EuclideanSpace ℝ ι} {r s : ℝ} (hrs : r < s)
    (hw : HasWeakLaplacianIn (Metric.ball z s) u l)
    {a : EuclideanSpace ℝ ι → ℝ} (ha : IsTest a) (has : tsupport a ⊆ Metric.ball z r)
    (ha1 : ∀ x, |a x| ≤ 1) :
    ∃ g, HasH1Gradient (fun x => a x • u x) g := by
  let δ : ℝ := (s-r)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ ι) := fun k =>
    ⟨δ / ((k : ℝ) + 1) / 2, δ / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hr : Tendsto (fun k => (b k).rOut) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => δ / ((k : ℝ)+1)) atTop (𝓝 0)
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hbr : ∀ᶠ k in atTop, (b k).rOut ≤ 2 * (b k).rIn :=
    Eventually.of_forall fun k => by simp only [b]; linarith
  have hbδ (k : ℕ) : (b k).rOut ≤ δ := by
    change δ / ((k : ℝ)+1) ≤ δ
    exact div_le_self hδ.le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ))])
  let η := fun k => (b k).normed volume
  have hη : ∀ k, IsTest (η k) := fun k => ⟨(b k).contDiff_normed, (b k).hasCompactSupport_normed⟩
  let v := fun k => η k ⋆[lsmul ℝ ℝ, volume] u
  let w := fun k => η k ⋆[lsmul ℝ ℝ, volume] l
  have hv : ∀ k, MemLp (v k) 2 volume := fun k => (memLp_convolution_and_eLpNorm_le hu (b k)).1
  have hw' : ∀ k, MemLp (w k) 2 volume := fun k => (memLp_convolution_and_eLpNorm_le hl (b k)).1
  have hsm (k : ℕ) : ContDiff ℝ ∞ (v k) :=
    contDiff_convolution (hη k) (hu.locallyIntegrable (by norm_num))
  have hvc (k : ℕ) : HasCompactSupport (v k) := by
    refine HasCompactSupport.intro (huc.isCompact.cthickening (r := δ)) ?_
    intro x hx
    by_contra hn
    refine hx ?_
    obtain ⟨y,hy,q,hq,rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hn
    have hy' : ‖y‖ ≤ δ := by
      change y ∈ Function.support ((b k).normed volume) at hy
      rw [(b k).support_normed_eq] at hy
      exact (mem_ball_zero_iff.1 hy).le.trans (hbδ k)
    exact Metric.mem_cthickening_of_dist_le (y + q) q δ (tsupport u) (subset_closure hq)
      (by simpa using hy')
  have hT (k : ℕ) : IsTest (v k) := ⟨hsm k,hvc k⟩
  have hV (k : ℕ) : HasH1Gradient (v k) (fun i => partialDeriv i (v k)) :=
    (hT k).hasH1Gradient
  have hloc (k : ℕ) (x : EuclideanSpace ℝ ι) (hx : x ∈ Metric.ball z r) :
      Δ (v k) x = w k x := by
    have htest := isTest_reflect (hη k) x
    have hS : tsupport (fun y => η k (x-y)) ⊆ Metric.closedBall x δ := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      have hye : x-y ∈ Function.support ((b k).normed volume) := hy
      rw [(b k).support_normed_eq] at hye
      have hy' : ‖x-y‖ ≤ δ := (mem_ball_zero_iff.1 hye).le.trans (hbδ k)
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      exact hy'
    have hss : Metric.closedBall x δ ⊆ Metric.ball z s := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball] at hx ⊢
      have htri := dist_triangle y x z
      dsimp [δ] at hy
      linarith
    exact laplacian_convolution_of_weak_at (hη k) (hu.locallyIntegrable (by norm_num)) x
      (hw _ htest (hS.trans hss))
  have hloc' (k : ℕ) : HasWeakLaplacianIn (Metric.ball z r) (v k) (w k) := by
    intro ψ hψ hψs
    rw [((hT k).hasH2Laplacian_of_compact).weak ψ hψ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ψ x • Δ (v k) x = ψ x • w k x
    by_cases hxs : x ∈ tsupport ψ
    · rw [hloc k x (hψs hxs)]
    · simp [image_eq_zero_of_notMem_tsupport hxs]
  have hU : L2Limit Set.univ v u := ⟨hv,hu,tendsto_convolution hu hr hbr,
    fun _ _ h => (h (Set.mem_univ _)).elim,ae_of_all _ fun _ h => (h (Set.mem_univ _)).elim⟩
  have hW : L2Limit Set.univ w l := ⟨hw',hl,tendsto_convolution hl hr hbr,
    fun _ _ h => (h (Set.mem_univ _)).elim,ae_of_all _ fun _ h => (h (Set.mem_univ _)).elim⟩
  have hA := ha.isBoundedSmooth_of_compact
  obtain ⟨B,hB⟩ := hA.bounded_deriv
  let A : ℝ := √(∑ _i : ι, |B| ^ 2)
  have hA' : ∀ x, ∑ i, partialDeriv i a x ^ 2 ≤ A ^ 2 := by
    intro x
    dsimp [A]
    rw [Real.sq_sqrt (by positivity)]
    exact Finset.sum_le_sum fun i _ => by
      rw [← sq_abs (partialDeriv i a x)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hB i x).trans (le_abs_self _)) 2
  let D := fun k => (2 * (A ^ 2 + 1 / 2)) * (∫ x, ‖v k x-u x‖ ^ 2) +
      ∫ x, ‖w k x-l x‖ ^ 2
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa [D] using (hU.tendsto_integral_sq_sub.const_mul _).add hW.tendsto_integral_sq_sub
  let G := fun k i => mulGradient a (v k) (fun j => partialDeriv j (v k)) i
  have hG (k : ℕ) : HasH1Gradient (fun x => a x • v k x) (G k) := (hV k).mul hA
  have hbound (j k : ℕ) (i : ι) :
      (∫ x, ‖G j i x-G k i x‖ ^ 2) ≤ D j + D k := by
    have hdiff : HasWeakLaplacianIn (Metric.ball z r) (v j-v k) (w j-w k) := by
      intro ψ hψ hψs
      simp only [Pi.sub_apply,smul_sub]
      rw [integral_sub (L2Limit.integrable_smul hψ.laplacian.memLp (hv j))
        (L2Limit.integrable_smul hψ.laplacian.memLp (hv k)),
        hloc' j ψ hψ hψs,hloc' k ψ hψ hψs,
        integral_sub (L2Limit.integrable_smul hψ.memLp (hw' j))
        (L2Limit.integrable_smul hψ.memLp (hw' k))]
    have hE := ((hV j).sub (hV k)).local_caccioppoli ((hw' j).sub (hw' k)) hdiff
      Metric.isOpen_ball ha has hA' ha1
    have he (i : ι) (x : EuclideanSpace ℝ ι) :
        mulGradient a (v j-v k) ((fun i => partialDeriv i (v j)) -
          (fun i => partialDeriv i (v k))) i x = G j i x-G k i x := by
      simp only [mulGradient,Pi.sub_apply,smul_sub,G]
      abel
    change (∑ i, ∫ x, ‖mulGradient a (v j-v k) ((fun i => partialDeriv i (v j)) -
      (fun i => partialDeriv i (v k))) i x‖ ^ 2) ≤ _ at hE
    simp only [he] at hE
    have hsingle : (∫ x, ‖G j i x-G k i x‖ ^ 2) ≤
        ∑ i, ∫ x, ‖G j i x-G k i x‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ∫ x, ‖G j i x-G k i x‖ ^ 2)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : (∫ x in Metric.ball z r, ‖v j x-v k x‖ ^ 2) ≤ ∫ x, ‖v j x-v k x‖ ^ 2 :=
      setIntegral_le_integral (((hv j).sub (hv k)).integrable_norm_pow two_ne_zero)
        (ae_of_all _ fun x => sq_nonneg _)
    have h2 : (∫ x in Metric.ball z r, ‖w j x-w k x‖ ^ 2) ≤ ∫ x, ‖w j x-w k x‖ ^ 2 :=
      setIntegral_le_integral (((hw' j).sub (hw' k)).integrable_norm_pow two_ne_zero)
        (ae_of_all _ fun x => sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left ((h1.trans (integral_diff_sq_le v u hv hu j k)))
      (show 0 ≤ A ^ 2+1/2 by positivity)
    have h4 := mul_le_mul_of_nonneg_left ((h2.trans (integral_diff_sq_le w l hw' hl j k)))
      (show (0 : ℝ) ≤ 1/2 by norm_num)
    have hh := hsingle.trans hE
    dsimp [D]
    simp only [Pi.sub_apply] at h3 h4 hh
    linarith
  have hlim (i : ι) : ∃ f, L2Limit Set.univ (fun k => G k i) f :=
    exists_l2Limit (fun k => (hG k).memLp_gradient i) hD fun j k => hbound j k i
  choose g hg using hlim
  have hcut : L2Limit Set.univ (fun k x => a x • v k x) (fun x => a x • u x) :=
    hU.smul ha.smooth.continuous.aestronglyMeasurable (C := 1) fun x _ => ha1 x
  exact ⟨g, HasH1Gradient.of_limit hG hcut hg⟩

/-- Local recovery of H² from a distributional L² equation. The cutoff agrees with the original
function wherever it is one; its Laplacian agrees with the given source on any open set there. -/
theorem exists_cutoff_hasH2_of_weak_ball (hu : MemLp u 2 volume) (huc : HasCompactSupport u)
    (hl : MemLp l 2 volume) {z : EuclideanSpace ℝ ι} {r s : ℝ} (hrs : r < s)
    (hw : HasWeakLaplacianIn (Metric.ball z s) u l)
    {a : EuclideanSpace ℝ ι → ℝ} (ha : IsTest a) (has : tsupport a ⊆ Metric.ball z r) :
    ∃ g l', HasH2Laplacian (fun x => a x • u x) g l' ∧
      ∀ V : Set (EuclideanSpace ℝ ι), IsOpen V → V ⊆ Metric.ball z r →
        (∀ x ∈ V, a x = 1) → Set.EqOn l' l V := by
  let r' := (r+s)/2
  have hrr : r < r' := by dsimp [r']; linarith
  have hrs' : r' < s := by dsimp [r']; linarith
  have hclosed : Metric.closedBall z r ⊆ Metric.ball z r' := by
    intro x hx
    exact (Metric.mem_closedBall.1 hx).trans_lt hrr
  obtain ⟨b,hb,hbs,hb1,V,hV,hVs,hbV⟩ :=
    exists_cutoff_eq_one Metric.isOpen_ball (isCompact_closedBall z r) hclosed
  obtain ⟨g,hg⟩ := exists_cutoff_hasH1_of_weak_ball hu huc hl hrs' hw hb hbs
    fun x => by rw [abs_of_nonneg (hb1 x).1]; exact (hb1 x).2
  have hbEq : Set.EqOn (fun x => b x • u x) u (Metric.ball z r) := by
    intro x hx
    change b x • u x = u x
    rw [hbV x (hVs (Metric.ball_subset_closedBall hx)),one_smul]
  have hlocal : HasWeakLaplacianIn (Metric.ball z r) u l :=
    fun η hη hs => hw η hη (hs.trans (Metric.ball_subset_ball hrs.le))
  have hcut := hg.cutoff_laplacian hl (hlocal.congr_on hbEq (fun _ _ => rfl)) ha has
  have he : (fun x => a x • b x • u x) = fun x => a x • u x := by
    funext x
    by_cases hx : x ∈ tsupport a
    · exact congrArg (fun v : F => a x • v) (hbEq (has hx))
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]
  rw [he] at hcut
  refine ⟨_,_,hcut,fun U hU hUs haU x hx => ?_⟩
  simp [haU x hx, partialDeriv_eq_zero_of_eq_one hU haU hx, laplacian_eq_zero_of_eq_one hU haU hx]

end MolecularGround
