module

public import MolecularGround.Analysis.HighOrderFourierBound
public import MolecularGround.Analysis.LocalSobolevOrders

/-!
# Uniform limits from weak Sobolev derivatives

If a function and enough of its iterated weak Laplacians are in `L²`, then its smooth
approximations converge uniformly.
-/

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace FourierTransform Laplacian ContDiff Convolution

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {u l : EuclideanSpace ℝ ι → ℂ} {g : ι → EuclideanSpace ℝ ι → ℂ}

/-- A Sobolev function of order k+2 has a weak Laplacian of order k. -/
lemma HasSobolevOrder.exists_laplacian {k : ℕ} (h : HasSobolevOrder (k+2) u) :
    ∃ g l, HasH2Laplacian u g l ∧ HasSobolevOrder k l := by
  obtain ⟨g,hg,hk⟩ := h
  choose H hH hHk using hk
  let l := fun x => ∑ i, H i i x
  have hl : HasSobolevOrder k l := by
    have hh := HasSobolevOrder.sum Finset.univ (fun i _ => hHk i i)
    convert hh using 1
    funext x
    simp [l,Finset.sum_apply]
  refine ⟨g,l,⟨hg,hl.memLp,fun η hη => ?_⟩,hl⟩
  have he (i : ι) := hg.weak _ (hη.partialDeriv i) i
  have he' (i : ι) := (hH i).weak _ hη i
  simp only [laplacian_eq_sum_partialDeriv hη.smooth,Finset.sum_smul,l,Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ => L2Limit.integrable_smul
    ((hη.partialDeriv i).partialDeriv i).memLp hg.memLp,
    integral_finsetSum _ fun i _ => L2Limit.integrable_smul hη.memLp ((hH i).memLp_gradient i)]
  exact Finset.sum_congr rfl fun i _ => by rw [he,he',neg_neg]

/-- `l` is the `m`-th iterated weak Laplacian of `f`, with all functions in between in `L²`. -/
def HasLaplaceChain : ℕ → (EuclideanSpace ℝ ι → ℂ) → (EuclideanSpace ℝ ι → ℂ) → Prop
  | 0,f,l => f = l ∧ MemLp f 2 volume
  | m+1,f,l => ∃ g v, HasH2Laplacian f g v ∧ HasLaplaceChain m v l

namespace HasLaplaceChain

lemma memLp_input : ∀ {m : ℕ} {f l : EuclideanSpace ℝ ι → ℂ}, HasLaplaceChain m f l → MemLp f 2 volume
  | 0,_,_,h => h.2
  | _+1,_,_,⟨_,_,h,_⟩ => h.hasH1Gradient.memLp

lemma memLp_output : ∀ {m : ℕ} {f l : EuclideanSpace ℝ ι → ℂ}, HasLaplaceChain m f l → MemLp l 2 volume
  | 0,_,_,h => h.1 ▸ h.2
  | _+1,_,_,⟨_,_,_,h⟩ => memLp_output h

end HasLaplaceChain

lemma HasSobolevOrder.exists_laplaceChain {m : ℕ} (h : HasSobolevOrder (2*m) u) :
    ∃ l, HasLaplaceChain m u l := by
  induction m generalizing u with
  | zero => exact ⟨u,rfl,h.memLp⟩
  | succ m ih =>
    have hh : HasSobolevOrder (2*m+2) u := by simpa [Nat.mul_succ] using h
    obtain ⟨g,v,hv,hvk⟩ := hh.exists_laplacian
    obtain ⟨l,hl⟩ := ih hvk
    exact ⟨l,g,v,hv,hl⟩

/-- Iterated weak Laplacians commute with convolutions. -/
lemma HasLaplaceChain.convolution {η : EuclideanSpace ℝ ι → ℝ} (hη : IsTest η) :
    ∀ {m : ℕ} {f l : EuclideanSpace ℝ ι → ℂ}, HasLaplaceChain m f l →
      lapPower m (η ⋆[lsmul ℝ ℝ, volume] f) = η ⋆[lsmul ℝ ℝ, volume] l
  | 0, f, l, h => by rw [lapPower,h.1]
  | m+1,f,l,⟨g,v,h,h'⟩ => by
      rw [lapPower]
      have he : Δ (η ⋆[lsmul ℝ ℝ, volume] f) = η ⋆[lsmul ℝ ℝ, volume] v := by
        ext x
        exact laplacian_convolution_of_weak_at hη
          (h.hasH1Gradient.memLp.locallyIntegrable (by norm_num)) x (h.weak _ (isTest_reflect hη x))
      rw [he]
      exact convolution hη h'

/-- Bumps with shrinking supports. -/
def unitBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ ι) :=
  ⟨1/((n:ℝ)+1)/2,1/((n:ℝ)+1),by positivity,half_lt_self (by positivity)⟩

/-- Smooth approximations of a function in `L²`. -/
def smoothApprox (f : EuclideanSpace ℝ ι → ℂ) (n : ℕ) : EuclideanSpace ℝ ι → ℂ :=
  (unitBump n).normed volume ⋆[lsmul ℝ ℝ,volume] f

lemma smoothApprox_isTest (hu : MemLp u 2 volume) (huc : HasCompactSupport u) (n : ℕ) :
    IsTest (smoothApprox u n) := by
  have hη : IsTest ((unitBump n : ContDiffBump (0 : EuclideanSpace ℝ ι)).normed volume) :=
    ⟨(unitBump n).contDiff_normed,(unitBump n).hasCompactSupport_normed⟩
  refine ⟨contDiff_convolution hη (hu.locallyIntegrable (by norm_num)), ?_⟩
  refine HasCompactSupport.intro (huc.isCompact.cthickening (r := 1)) ?_
  intro x hx
  by_contra hn
  refine hx ?_
  obtain ⟨y,hy,q,hq,rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hn
  have hy' : ‖y‖ ≤ 1 := by
    rw [(unitBump n).support_normed_eq] at hy
    have h1 : ‖y‖ < 1/((n:ℝ)+1) := mem_ball_zero_iff.1 hy
    exact h1.le.trans ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ))]))
  exact Metric.mem_cthickening_of_dist_le (y + q) q 1 (tsupport u) (subset_closure hq)
    (by simpa using hy')

lemma smoothApprox_l2Limit (hu : MemLp u 2 volume) : L2Limit Set.univ (smoothApprox u) u := by
  have hr : Tendsto (fun k => (unitBump (ι := ι) k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbr : ∀ᶠ k in atTop, (unitBump (ι := ι) k).rOut ≤ 2*(unitBump (ι := ι) k).rIn :=
    Eventually.of_forall fun k => by simp [unitBump]; linarith
  exact ⟨fun k => (memLp_convolution_and_eLpNorm_le hu (unitBump k)).1,hu,
    tendsto_convolution hu hr hbr,fun _ _ h => (h (Set.mem_univ _)).elim,
    ae_of_all _ fun _ h => (h (Set.mem_univ _)).elim⟩

lemma HasLaplaceChain.lapPower_smoothApprox (h : HasLaplaceChain m u l) (n : ℕ) :
    lapPower m (smoothApprox u n) = smoothApprox l n :=
  h.convolution ⟨(unitBump n).contDiff_normed,(unitBump n).hasCompactSupport_normed⟩

/-- If enough iterated weak Laplacians are in `L²`, then the smooth approximations converge
uniformly to a continuous function. -/
theorem HasLaplaceChain.exists_uniform_smoothApprox_limit {m : ℕ} (h : HasLaplaceChain m u l)
    (hm : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < 4*m)
    (ht : ∀ k, IsTest (smoothApprox u k)) :
    ∃ U : EuclideanSpace ℝ ι → ℂ, Continuous U ∧ U =ᵐ[volume] u ∧
      TendstoUniformly (smoothApprox u) U atTop := by
  obtain ⟨C, -, h1⟩ := exists_uniform_limit (ι := ι) m hm
  obtain ⟨U, h2, h3, h4, -⟩ := h1 ht (smoothApprox_l2Limit h.memLp_input)
    (by simpa only [h.lapPower_smoothApprox] using smoothApprox_l2Limit h.memLp_output)
  exact ⟨U, h2, h3, h4⟩

end MolecularGround
