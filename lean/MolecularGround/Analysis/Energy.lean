module

public import MolecularGround.Analysis.Products

/-!
# The energy of a localized function

`∑ ∫ |∇(ζ f)|² = ∫ |∇ζ|² |f|² - ∫ ζ² ⟨Δf, f⟩` for `f` in `H²` and a test function `ζ`
(`HasH2Laplacian.sum_integral_sq_smul`), and cutoffs that tend to one (`exists_cutoff`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff Laplacian InnerProductSpace

public section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f : EuclideanSpace ℝ ι → F} {g : ι → EuclideanSpace ℝ ι → F} {l : EuclideanSpace ℝ ι → F}

/-- The product of a bounded function and a function in `L²`. -/
lemma memLp_smul_of_bounded {α : Type*} [MeasureSpace α] {b : α → ℝ} {v : α → F}
    (hb : AEStronglyMeasurable b volume) {C : ℝ} (hC : ∀ x, |b x| ≤ C) (hv : MemLp v 2 volume) :
    MemLp (fun x => b x • v x) 2 volume :=
  MemLp.of_le_mul (c := C) hv (hb.smul hv.aestronglyMeasurable) <| ae_of_all _ fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

omit [DecidableEq ι] in
lemma memLp_smul_of_compact {b : EuclideanSpace ℝ ι → ℝ} (hb : Continuous b)
    (hc : HasCompactSupport b) (hf : MemLp f 2 volume) : MemLp (fun x => b x • f x) 2 volume := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hb
  exact memLp_smul_of_bounded hb.aestronglyMeasurable hC hf

section Support

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {u v : EuclideanSpace ℝ ι → V} {s : Set (EuclideanSpace ℝ ι)}

/-- A weak derivative vanishes almost everywhere off a closed set outside of which the function is
zero. -/
lemma ae_eq_zero_of_weak_partialDeriv (hs : IsClosed s) (hv : LocallyIntegrable v volume) {i : ι}
    (h : ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η →
      ∫ x, partialDeriv i η x • u x = -∫ x, η x • v x)
    (hu : ∀ x ∉ s, u x = 0) : ∀ᵐ x, x ∉ s → v x = 0 := by
  refine hs.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hv.locallyIntegrableOn _)
    fun η hη hc hηs => ?_
  rw [← neg_eq_zero, ← h η ⟨hη, hc⟩]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s
  · simp [partialDeriv_eq_zero_of_notMem_tsupport (fun h => hηs h hx) i]
  · simp [hu x hx]

omit [DecidableEq ι] in
/-- The same for a weak Laplacian. -/
lemma ae_eq_zero_of_weak_laplacian (hs : IsClosed s) (hv : LocallyIntegrable v volume)
    (h : ∀ η : EuclideanSpace ℝ ι → ℝ, IsTest η → ∫ x, Δ η x • u x = ∫ x, η x • v x)
    (hu : ∀ x ∉ s, u x = 0) : ∀ᵐ x, x ∉ s → v x = 0 := by
  refine hs.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hv.locallyIntegrableOn _)
    fun η hη hc hηs => ?_
  rw [← h η ⟨hη, hc⟩]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s
  · simp [laplacian_eq_zero_of_notMem_tsupport fun h => hηs h hx]
  · simp [hu x hx]

end Support

variable [CompleteSpace F]

/-- `-∫ ⟨Δf, f⟩ = ∑ ∫ |∂ᵢf|²` for compact support. -/
lemma HasH2Laplacian.integral_inner_laplacian (h : HasH2Laplacian f g l)
    (hc : HasCompactSupport f) : -∫ x, ⟪l x, f x⟫_ℝ = ∑ i, ∫ x, ‖g i x‖ ^ 2 := by
  obtain ⟨K, hK, u, hu, h0, h1, h2⟩ := h.hasH1Gradient.exists_smoothing_compact hc
  have key : ∀ k, -∫ x, ⟪Δ (u k) x, u k x⟫_ℝ =
      ∑ i, ∫ x, ⟪partialDeriv i (u k) x, partialDeriv i (u k) x⟫_ℝ := by
    intro k
    have hi := fun i => (hu k).partialDeriv i
    have int : ∀ {a b : EuclideanSpace ℝ ι → F}, IsTest a → IsTest b →
        Integrable fun x => ⟪a x, b x⟫_ℝ := fun ha hb =>
      integrable_inner_of_memLp ha.memLp
        hb.memLp
    simp only [laplacian_eq_sum_partialDeriv (hu k).smooth, sum_inner]
    rw [integral_finsetSum _ fun i _ => int ((hi i).partialDeriv i) (hu k),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_inner_partialDeriv ((hi i).smooth.differentiable (by simp))
      ((hu k).smooth.differentiable (by simp)) i (int ((hi i).partialDeriv i) (hu k))
      (int (hi i) (hi i)) (int (hi i) (hu k))]
  have l1 := ((h2 l h).integral_inner h0).neg
  have l2 := tendsto_finsetSum Finset.univ fun i _ => (h1 i).integral_inner (h1 i)
  simp only [key] at l1
  simpa only [real_inner_self_eq_norm_sq] using tendsto_nhds_unique l1 l2

omit [CompleteSpace F] in
/-- The product rule in `H²` for a test function. -/
lemma HasH2Laplacian.smul_test (h : HasH2Laplacian f g l) {ζ : EuclideanSpace ℝ ι → ℝ}
    (hζ : IsTest ζ) :
    HasH2Laplacian (fun x => ζ x • f x) (fun i x => ζ x • g i x + partialDeriv i ζ x • f x)
      fun x => ζ x • l x + (2 : ℝ) • ∑ i, partialDeriv i ζ x • g i x + Δ ζ x • f x := by
  have hH := h.hasH1Gradient
  have mem : ∀ {b : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → F}, IsTest b →
      MemLp v 2 volume → MemLp (fun x => b x • v x) 2 volume := fun hb hv =>
    memLp_smul_of_compact hb.smooth.continuous hb.compact hv
  have hi := fun i => hζ.partialDeriv i
  exact h.smul_of_memLp hζ.smooth (mem hζ hH.memLp)
    (fun i => (mem hζ (hH.memLp_gradient i)).add (mem (hi i) hH.memLp))
    (((mem hζ h.memLp_laplacian).add ((memLp_finsetSum Finset.univ fun i _ =>
      mem (hi i) (hH.memLp_gradient i)).const_smul (2 : ℝ))).add (mem hζ.laplacian hH.memLp))

/-- **Localized energy.** `∑ ∫ |∂ᵢ(ζ f)|² = ∑ ∫ |∂ᵢζ|² |f|² - ∫ ζ² ⟨Δf, f⟩`. -/
lemma HasH2Laplacian.sum_integral_sq_smul (h : HasH2Laplacian f g l)
    {ζ : EuclideanSpace ℝ ι → ℝ} (hζ : IsTest ζ) :
    ∑ i, ∫ x, ‖ζ x • g i x + partialDeriv i ζ x • f x‖ ^ 2 =
      (∑ i, ∫ x, partialDeriv i ζ x ^ 2 * ‖f x‖ ^ 2) - ∫ x, ζ x ^ 2 * ⟪l x, f x⟫_ℝ := by
  have hH := h.hasH1Gradient
  have hi := fun i => hζ.partialDeriv i
  have mem : ∀ {b : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → F}, IsTest b →
      MemLp v 2 volume → MemLp (fun x => b x • v x) 2 volume := fun hb hv =>
    memLp_smul_of_compact hb.smooth.continuous hb.compact hv
  have h2 := h.smul_test hζ
  have hc : HasCompactSupport fun x => ζ x • f x := hζ.compact.smul_right
  rw [← h2.integral_inner_laplacian hc]
  -- Integration by parts of the mixed term.
  have hp : ∀ i, IsTest fun x => ζ x * partialDeriv i ζ x := fun i =>
    ⟨hζ.smooth.mul (hi i).smooth, hζ.compact.mul_right⟩
  have hb : ∀ i, ∫ x, partialDeriv i (fun x => ζ x * partialDeriv i ζ x) x * ‖f x‖ ^ 2 =
      -(2 * ∫ x, ζ x * partialDeriv i ζ x * ⟪g i x, f x⟫_ℝ) := by
    intro i
    obtain ⟨C, hC⟩ := (hp i).compact.exists_bound_of_continuous (hp i).smooth.continuous
    obtain ⟨C', hC'⟩ := ((hp i).partialDeriv i).compact.exists_bound_of_continuous
      ((hp i).partialDeriv i).smooth.continuous
    exact hH.integral_partialDeriv_mul_sq (hp i).smooth i (C := max C C') fun x _ =>
      ⟨(hC x).trans (le_max_left _ _), (hC' x).trans (le_max_right _ _)⟩
  have hd : ∀ i x, partialDeriv i (fun x => ζ x * partialDeriv i ζ x) x =
      ζ x * partialDeriv i (partialDeriv i ζ) x + partialDeriv i ζ x ^ 2 := by
    intro i x
    rw [partialDeriv_mul (hζ.smooth.differentiable (by simp) x)
      ((hi i).smooth.differentiable (by simp) x)]
    ring
  have int : ∀ {b : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι → F}, IsTest b →
      MemLp v 2 volume → Integrable fun x => b x * ⟪v x, f x⟫_ℝ := fun hb hv => by
    simpa only [real_inner_smul_left] using integrable_inner_of_memLp (mem hb hv) hH.memLp
  have int' : ∀ {b : EuclideanSpace ℝ ι → ℝ}, IsTest b → Integrable fun x => b x * ‖f x‖ ^ 2 :=
    fun hb => by simpa only [real_inner_self_eq_norm_sq] using int hb hH.memLp
  have ht : ∀ {a b : EuclideanSpace ℝ ι → ℝ}, IsTest a → IsTest b → IsTest fun x => a x * b x :=
    fun ha hb => ⟨ha.smooth.mul hb.smooth, ha.compact.mul_right⟩
  have i1 : Integrable fun x => ζ x ^ 2 * ⟪l x, f x⟫_ℝ := by
    simpa only [pow_two] using int (ht hζ hζ) h.memLp_laplacian
  have i2 := fun i => int (hp i) (hH.memLp_gradient i)
  have i3 := fun i => int' (ht hζ ((hi i).partialDeriv i))
  have i4 : ∀ i, Integrable fun x => partialDeriv i ζ x ^ 2 * ‖f x‖ ^ 2 := fun i => by
    simpa only [pow_two (partialDeriv i ζ _)] using int' (ht (hi i) (hi i))
  have e1 : ∀ x, ⟪ζ x • l x + (2 : ℝ) • ∑ i, partialDeriv i ζ x • g i x + Δ ζ x • f x,
      ζ x • f x⟫_ℝ = ζ x ^ 2 * ⟪l x, f x⟫_ℝ +
        ∑ i, (2 * (ζ x * partialDeriv i ζ x * ⟪g i x, f x⟫_ℝ) +
          ζ x * partialDeriv i (partialDeriv i ζ) x * ‖f x‖ ^ 2) := by
    intro x
    simp only [laplacian_eq_sum_partialDeriv hζ.smooth, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, sum_inner, real_inner_self_eq_norm_sq, Finset.mul_sum, Finset.sum_mul]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have i5 : ∀ i, Integrable fun x => 2 * (ζ x * partialDeriv i ζ x * ⟪g i x, f x⟫_ℝ) +
      ζ x * partialDeriv i (partialDeriv i ζ) x * ‖f x‖ ^ 2 := fun i =>
    ((i2 i).const_mul 2).add (i3 i)
  simp only [e1]
  rw [integral_add i1 (integrable_finsetSum _ fun i _ => i5 i),
    integral_finsetSum _ fun i _ => i5 i]
  have e2 : ∀ i, ∫ x, (2 * (ζ x * partialDeriv i ζ x * ⟪g i x, f x⟫_ℝ) +
      ζ x * partialDeriv i (partialDeriv i ζ) x * ‖f x‖ ^ 2) =
      -∫ x, partialDeriv i ζ x ^ 2 * ‖f x‖ ^ 2 := by
    intro i
    have h3 := hb i
    simp only [hd, add_mul] at h3
    rw [integral_add (i3 i) (i4 i)] at h3
    rw [integral_add ((i2 i).const_mul 2) (i3 i), integral_const_mul]
    linarith
  simp only [e2, Finset.sum_neg_distrib]
  ring

omit [CompleteSpace F] in
/-- Cutoffs that tend to one, with derivatives that tend to zero uniformly. -/
lemma exists_cutoff (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ (χ : ℕ → EuclideanSpace ℝ ι → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ k, IsTest (χ k)) ∧
      (∀ k x, |χ k x| ≤ 1) ∧ (∀ x, ∀ᶠ k in atTop, χ k x = 1) ∧
      (∀ k i x, |partialDeriv i (χ k) x| ≤ C / (k + 1)) ∧ ∀ k x, |Δ (χ k) x| ≤ C / (k + 1) := by
  let β : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : IsTest β := ⟨β.contDiff, β.hasCompactSupport⟩
  obtain ⟨C₁, h1⟩ : ∃ C, ∀ i x, |partialDeriv i β x| ≤ C := by
    choose C hC using fun i => (hβ.partialDeriv i).compact.exists_bound_of_continuous
      (hβ.partialDeriv i).smooth.continuous
    exact ⟨∑ i, |C i|, fun i x => ((hC i x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i))⟩
  obtain ⟨C₂, h2⟩ := hβ.laplacian.compact.exists_bound_of_continuous hβ.laplacian.smooth.continuous
  have hc : ∀ k : ℕ, 0 < ((k : ℝ) + 1)⁻¹ := fun k => by positivity
  have hs : ∀ k : ℕ, ContDiff ℝ ∞ fun x => β (((k : ℝ) + 1)⁻¹ • x) := fun k =>
    β.contDiff.comp (contDiff_const_smul _)
  refine ⟨fun k x => β (((k : ℝ) + 1)⁻¹ • x), max |C₁| |C₂|, (abs_nonneg _).trans
    (le_max_left _ _), fun k => ⟨hs k, β.hasCompactSupport.comp_smul (hc k).ne'⟩, fun k x => ?_,
    fun x => ?_, fun k i x => ?_, fun k x => ?_⟩
  · rw [abs_of_nonneg β.nonneg]
    exact β.le_one
  · have h3 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ • x) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    filter_upwards [h3.eventually (Metric.closedBall_mem_nhds 0 one_pos)] with k hk
    exact β.one_of_mem_closedBall hk
  · rw [partialDeriv_comp_smul, smul_eq_mul, abs_mul, abs_of_pos (hc k), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (((h1 i _).trans (le_abs_self _)).trans (le_max_left _ _))
      (hc k).le
  · have h4 : ∀ i, partialDeriv i (fun x => β (((k : ℝ) + 1)⁻¹ • x)) =
        fun x => ((k : ℝ) + 1)⁻¹ • partialDeriv i β (((k : ℝ) + 1)⁻¹ • x) := fun i =>
      funext fun x => partialDeriv_comp_smul _ _ i x
    have h5 : Δ (fun x => β (((k : ℝ) + 1)⁻¹ • x)) x =
        ((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1)⁻¹ * Δ (⇑β) (((k : ℝ) + 1)⁻¹ • x)) := by
      rw [laplacian_eq_sum_partialDeriv (hs k), laplacian_eq_sum_partialDeriv β.contDiff,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h4]
      have h6 := partialDeriv_comp_smul ((k : ℝ) + 1)⁻¹
        (fun y => ((k : ℝ) + 1)⁻¹ • partialDeriv i β y) i x
      rw [h6, partialDeriv, fderiv_fun_const_smul
        ((hβ.partialDeriv i).smooth.differentiable (by simp) _)]
      rfl
    rw [h5, abs_mul, abs_mul, abs_of_pos (hc k), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hc k).le
    have h7 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
    exact (mul_le_of_le_one_left (abs_nonneg _) h7).trans
      (((h2 _).trans (le_abs_self _)).trans (le_max_right _ _))

end MolecularGround
