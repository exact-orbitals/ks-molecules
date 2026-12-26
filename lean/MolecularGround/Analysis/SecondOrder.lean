module

public import MolecularGround.Analysis.Limits
public import MolecularGround.Analysis.TraceBound

/-!
# Test functions that converge in `H²`

Every function in `H²` has all second derivatives in `L²`, and there are test functions that
converge to it with all derivatives of first and second order
(`HasH2Laplacian.exists_testLimit`). So an identity between integrals that is quadratic in the
function and has bounded coefficients needs a proof for test functions only.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public section

namespace MolecularGround

section Coefficients

variable {α F : Type*} [MeasureSpace α] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Functions that converge almost everywhere under one bound in `L²` converge in `L²`. -/
lemma L2Limit.of_dominated {v : ℕ → α → F} {f : α → F} {B : α → ℝ} (hB : MemLp B 2 volume)
    (hv : ∀ k, AEStronglyMeasurable (v k) volume) (h : ∀ k, ∀ᵐ x, ‖v k x‖ ≤ B x)
    (hf : ∀ᵐ x, Tendsto (fun k => v k x) atTop (𝓝 (f x))) : L2Limit Set.univ v f := by
  have hm : AEStronglyMeasurable f volume := aestronglyMeasurable_of_tendsto_ae _ hv hf
  have h' : ∀ᵐ x, ‖f x‖ ≤ B x := by
    filter_upwards [hf, ae_all_iff.2 h] with x hx h1
    exact le_of_tendsto hx.norm (.of_forall h1)
  have h1 : ∀ {w : α → F}, AEStronglyMeasurable w volume → (∀ᵐ x, ‖w x‖ ≤ B x) →
      MemLp w 2 volume := fun hw hle =>
    hB.of_le hw (hle.mono fun x hx => hx.trans (Real.le_norm_self _))
  have h2 := h1 hm h'
  refine .of_integral_sq_sub (fun k => h1 (hv k) (h k)) h2 ?_
  have h5 := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun k x => ‖v k x - f x‖ ^ 2) (f := fun _ => 0) (fun x => 4 * ‖B x‖ ^ 2)
    (fun k => ((hv k).sub hm).norm.pow 2) ((hB.integrable_norm_pow two_ne_zero).const_mul _) ?_ ?_
  · simpa using h5
  · intro k
    filter_upwards [h k, h'] with x hx hx'
    have h6 : 0 ≤ B x := (norm_nonneg _).trans hx
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg h6]
    nlinarith [norm_sub_le (v k x) (f x), norm_nonneg (v k x - f x)]
  · filter_upwards [hf] with x hx
    have h6 : Tendsto (fun k => v k x - f x) atTop (𝓝 0) := by simpa using hx.sub_const (f x)
    simpa using h6.norm.pow 2

/-- Bounded linear maps that converge almost everywhere respect limits in `L²`. -/
lemma L2Limit.clm_tendsto {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {u : ℕ → α → F} {f : α → F} (h : L2Limit Set.univ u f) {A : ℕ → α → F →L[ℝ] G}
    {B : α → F →L[ℝ] G} (hA : ∀ k, AEStronglyMeasurable (A k) volume) {C : ℝ}
    (hC : ∀ k x, ‖A k x‖ ≤ C) (hB : ∀ᵐ x, Tendsto (fun k => A k x) atTop (𝓝 (B x))) :
    L2Limit Set.univ (fun k x => A k x (u k x)) fun x => B x (f x) := by
  have hm : ∀ {v : α → F}, MemLp v 2 volume → ∀ k,
      AEStronglyMeasurable (fun x => A k x (v x)) volume := fun hv k =>
    (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).aestronglyMeasurable_comp₂ (hA k)
      hv.aestronglyMeasurable
  have hle : ∀ k x (y : F), ‖A k x y‖ ≤ C * ‖y‖ := fun k x y => (A k x).le_of_opNorm_le (hC k x) y
  have h1 : L2Limit Set.univ (fun k x => A k x (f x)) fun x => B x (f x) :=
    .of_dominated (h.memLp_limit.norm.const_mul C) (hm h.memLp_limit)
      (fun k => ae_of_all _ fun x => hle k x _)
      (hB.mono fun x hx => (continuous_eval_const (f x)).continuousAt.tendsto.comp hx)
  have h2 : ∀ k, MemLp (fun x => A k x (u k x - f x)) 2 volume := fun k =>
    ((h.memLp k).sub h.memLp_limit).of_le_mul (hm ((h.memLp k).sub h.memLp_limit) k)
      (ae_of_all _ fun x => hle k x _)
  have h3 : L2Limit Set.univ (fun k x => A k x (u k x - f x)) fun _ => 0 := by
    refine .of_integral_sq_sub h2 .zero ?_
    refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_)
      (by simpa using h.tendsto_integral_sq_sub.const_mul (C ^ 2))
    have i1 : Integrable fun x => ‖u k x - f x‖ ^ 2 :=
      ((h.memLp k).sub h.memLp_limit).integrable_norm_pow two_ne_zero
    simp only [sub_zero]
    rw [← integral_const_mul]
    refine integral_mono ((h2 k).integrable_norm_pow two_ne_zero) (i1.const_mul _) fun x => ?_
    simp only [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hle k x _) 2
  simpa only [← map_add, sub_add_cancel, zero_add] using h3.add h1

/-- Bounded coefficients that converge almost everywhere respect limits in `L²`. -/
lemma L2Limit.smul_tendsto {u : ℕ → α → F} {f : α → F} (h : L2Limit Set.univ u f)
    {a : ℕ → α → ℝ} {b : α → ℝ} (ha : ∀ k, AEStronglyMeasurable (a k) volume) {C : ℝ}
    (hC : ∀ k x, |a k x| ≤ C) (hb : ∀ᵐ x, Tendsto (fun k => a k x) atTop (𝓝 (b x))) :
    L2Limit Set.univ (fun k x => a k x • u k x) fun x => b x • f x :=
  h.clm_tendsto (A := fun k x => a k x • ContinuousLinearMap.id ℝ F)
    (B := fun x => b x • ContinuousLinearMap.id ℝ F) (fun k => (ha k).smul_const _)
    (C := C) (fun k x => by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC k x))
    (hb.mono fun x hx => hx.smul_const _)

end Coefficients

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F} {l : EuclideanSpace ℝ ι → F}
  {h : ι → ι → EuclideanSpace ℝ ι → F} {u : ℕ → EuclideanSpace ℝ ι → F}

/-- The test functions `u k` converge to `f` in `H²`, with the first derivatives `g i` and the
second derivatives `h i j` of `f`. -/
structure TestLimit (u : ℕ → EuclideanSpace ℝ ι → F) (f : EuclideanSpace ℝ ι → F)
    (g : ι → EuclideanSpace ℝ ι → F) (h : ι → ι → EuclideanSpace ℝ ι → F) : Prop where
  isTest : ∀ k, IsTest (u k)
  limit : L2Limit Set.univ u f
  gradient : ∀ i, L2Limit Set.univ (fun k => partialDeriv i (u k)) (g i)
  second : ∀ i j, L2Limit Set.univ (fun k => partialDeriv j (partialDeriv i (u k))) (h i j)

namespace TestLimit

lemma laplacian (hu : TestLimit u f g h) :
    L2Limit Set.univ (fun k => Δ (u k)) fun x => ∑ i, h i i x := by
  have h1 := L2Limit.sum (s := Finset.univ) fun i _ => hu.second i i
  have h2 : (fun k => Δ (u k)) = fun k x => ∑ i, partialDeriv i (partialDeriv i (u k)) x :=
    funext fun k => funext (laplacian_eq_sum_partialDeriv (hu.isTest k).smooth)
  rwa [h2]

/-- The first derivatives are in `H¹`. -/
lemma hasH1Gradient_gradient [CompleteSpace F] (hu : TestLimit u f g h) (i : ι) :
    HasH1Gradient (g i) (h i) :=
  .of_limit (fun k => ((hu.isTest k).partialDeriv i).hasH1Gradient) (hu.gradient i) (hu.second i)

end TestLimit

/-- Limits of functions in `H²`. -/
lemma HasH2Laplacian.of_limit {v : ℕ → EuclideanSpace ℝ ι → F}
    {dv : ℕ → ι → EuclideanSpace ℝ ι → F} {lv : ℕ → EuclideanSpace ℝ ι → F}
    (hv : ∀ k, HasH2Laplacian (v k) (dv k) (lv k)) (h0 : L2Limit Set.univ v f)
    (h1 : ∀ i, L2Limit Set.univ (fun k => dv k i) (g i)) (h2 : L2Limit Set.univ lv l) :
    HasH2Laplacian f g l := by
  refine ⟨.of_limit (fun k => (hv k).hasH1Gradient) h0 h1, h2.memLp_limit, fun η hη => ?_⟩
  refine tendsto_nhds_unique (h0.tendsto_integral_smul hη.laplacian.memLp) ?_
  simp only [(hv _).weak η hη]
  exact h2.tendsto_integral_smul hη.memLp

/-- **Test functions are dense in `H²`.** -/
theorem HasH2Laplacian.exists_testLimit [CompleteSpace F] (hf : HasH2Laplacian f g l) :
    ∃ u h, TestLimit u f g h ∧ l =ᵐ[volume] fun x => ∑ i, h i i x := by
  obtain ⟨v, hv, v0, v1, v2, -⟩ := hf.hasH1Gradient.exists_smoothing
  replace v0 := v0.mono_univ
  replace v1 := fun i => (v1 i).mono_univ
  replace v2 := (v2 l hf).mono_univ
  obtain ⟨χ, C, hC, hχ, hχ1, hχe, hχd, hχl⟩ := exists_cutoff ι
  have hle : ∀ k : ℕ, C / ((k : ℝ) + 1) ≤ C := fun k =>
    div_le_self hC (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hz : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  have t0 : ∀ {w : ℕ → EuclideanSpace ℝ ι → F} {b : EuclideanSpace ℝ ι → F},
      L2Limit Set.univ w b → L2Limit Set.univ (fun k x => χ k x • w k x) b := by
    intro w b hw
    have h1 := hw.smul_tendsto (b := fun _ => 1)
      (fun k => (hχ k).smooth.continuous.aestronglyMeasurable) hχ1
      (ae_of_all _ fun x => tendsto_const_nhds.congr' ((hχe x).mono fun k hk => hk.symm))
    simpa using h1
  have t1 : ∀ {w : ℕ → EuclideanSpace ℝ ι → F} {b : EuclideanSpace ℝ ι → F}
      {a : ℕ → EuclideanSpace ℝ ι → ℝ}, (∀ k, Continuous (a k)) →
      (∀ k x, |a k x| ≤ C / (k + 1)) → L2Limit Set.univ w b →
      L2Limit Set.univ (fun k x => a k x • w k x) fun _ => 0 := by
    intro w b a ha hb hw
    have h1 := hw.smul_tendsto (b := fun _ => 0) (fun k => (ha k).aestronglyMeasurable)
      (fun k x => (hb k x).trans (hle k))
      (ae_of_all _ fun x => squeeze_zero_norm (fun k => hb k x) hz)
    simpa using h1
  let u : ℕ → EuclideanSpace ℝ ι → F := fun k x => χ k x • v k x
  have hu : ∀ k, IsTest (u k) := fun k =>
    ⟨(hχ k).smooth.smul (hv k), (hχ k).compact.smul_right⟩
  have d1 : ∀ k i, partialDeriv i (u k) =
      fun x => χ k x • partialDeriv i (v k) x + partialDeriv i (χ k) x • v k x := fun k i =>
    funext fun x => partialDeriv_smul ((hχ k).smooth.differentiable (by simp) x)
      ((hv k).differentiable (by simp) x) i
  have u1 : ∀ i, L2Limit Set.univ (fun k => partialDeriv i (u k)) (g i) := by
    intro i
    simp only [d1]
    simpa using (t0 (v1 i)).add (t1 (fun k => ((hχ k).partialDeriv i).smooth.continuous)
      (fun k => hχd k i) v0)
  have u2 : L2Limit Set.univ (fun k => Δ (u k)) l := by
    have h1 : (fun k => Δ (u k)) = fun k x => χ k x • Δ (v k) x +
        (2 : ℝ) • ∑ i, partialDeriv i (χ k) x • partialDeriv i (v k) x + Δ (χ k) x • v k x :=
      funext fun k => funext fun x => laplacian_smul_eq (hχ k).smooth (hv k) x
    rw [h1]
    have h2 := L2Limit.sum (s := Finset.univ) fun i _ =>
      t1 (fun k => ((hχ k).partialDeriv i).smooth.continuous) (fun k => hχd k i) (v1 i)
    simpa using ((t0 v2).add (h2.const_smul 2)).add
      (t1 (fun k => (hχ k).laplacian.smooth.continuous) hχl v0)
  -- The second derivatives converge.
  have hd : ∀ j k, IsTest fun x => u j x - u k x := fun j k =>
    ⟨(hu j).smooth.sub (hu k).smooth, (hu j).compact.sub (hu k).compact⟩
  have dsub : ∀ {a b : EuclideanSpace ℝ ι → F}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ∀ i,
      partialDeriv i (fun x => a x - b x) = fun x => partialDeriv i a x - partialDeriv i b x := by
    intro a b ha hb i
    funext x
    rw [partialDeriv, fderiv_fun_sub (ha.differentiable (by simp) x)
      (hb.differentiable (by simp) x)]
    rfl
  have h3 : ∀ i m, ∃ h, L2Limit Set.univ (fun k => partialDeriv m (partialDeriv i (u k))) h := by
    intro i m
    refine exists_l2Limit (b := fun k => 2 * ∫ x, ‖Δ (u k) x - l x‖ ^ 2)
      (fun k => have h := ((hu k).partialDeriv i).partialDeriv m
        h.memLp)
      (by simpa using u2.tendsto_integral_sq_sub.const_mul 2) fun j k => ?_
    have h4 := (hd j k).sum_integral_sq_second
    have h5 : ∀ x, Δ (fun x => u j x - u k x) x = Δ (u j) x - Δ (u k) x := by
      intro x
      rw [laplacian_eq_sum_partialDeriv (hd j k).smooth,
        laplacian_eq_sum_partialDeriv (hu j).smooth, laplacian_eq_sum_partialDeriv (hu k).smooth,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dsub (hu j).smooth (hu k).smooth, dsub ((hu j).partialDeriv i).smooth
        ((hu k).partialDeriv i).smooth]
    have h6 : ∫ x, ‖partialDeriv m (partialDeriv i (u j)) x -
        partialDeriv m (partialDeriv i (u k)) x‖ ^ 2 ≤ ∫ x, ‖Δ (u j) x - Δ (u k) x‖ ^ 2 := by
      simp only [h5] at h4
      rw [← h4]
      have h7 : ∀ a b, 0 ≤ ∫ x, ‖partialDeriv b (partialDeriv a fun x => u j x - u k x) x‖ ^ 2 :=
        fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have h8 := (Finset.single_le_sum (fun b _ => h7 i b) (Finset.mem_univ m)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, ∫ x,
          ‖partialDeriv b (partialDeriv a fun x => u j x - u k x) x‖ ^ 2)
          (fun a _ => Finset.sum_nonneg fun b _ => h7 a b) (Finset.mem_univ i))
      rwa [dsub (hu j).smooth (hu k).smooth, dsub ((hu j).partialDeriv i).smooth
        ((hu k).partialDeriv i).smooth] at h8
    refine h6.trans ?_
    have i1 : ∀ k, Integrable fun x => ‖Δ (u k) x - l x‖ ^ 2 := fun k =>
      ((u2.memLp k).sub u2.memLp_limit).integrable_norm_pow two_ne_zero
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((i1 j).const_mul 2)
      ((i1 k).const_mul 2)]
    refine integral_mono (((u2.memLp j).sub (u2.memLp k)).integrable_norm_pow two_ne_zero)
      (((i1 j).const_mul 2).add ((i1 k).const_mul 2)) fun x => ?_
    have e1 := norm_sub_le (Δ (u j) x - l x) (Δ (u k) x - l x)
    rw [sub_sub_sub_cancel_right] at e1
    have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    change ‖Δ (u j) x - Δ (u k) x‖ ^ 2 ≤ 2 * ‖Δ (u j) x - l x‖ ^ 2 + 2 * ‖Δ (u k) x - l x‖ ^ 2
    nlinarith [sq_nonneg (‖Δ (u j) x - l x‖ - ‖Δ (u k) x - l x‖)]
  choose h hh using h3
  have hlim : TestLimit u f g h := ⟨hu, t0 v0, u1, hh⟩
  exact ⟨u, h, hlim, u2.ae_eq hlim.laplacian fun k => .rfl⟩

end MolecularGround
