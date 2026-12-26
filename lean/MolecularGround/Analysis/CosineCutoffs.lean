module

public import MolecularGround.Analysis.CompactForms
public import MolecularGround.Analysis.Energy
public import MolecularGround.Analysis.FormLimits
public import MolecularGround.Analysis.OrbitalBounds
public import MolecularGround.Analysis.SecondOrder

/-!
# Cutoffs `cos θ`

A cutoff `cos θ` has the partner `sin θ` with `cos² + sin² = 1`. So for every test function `u`

`q(cos θ · u) + q(sin θ · u) = q(u) + ½ ∫ |∇θ|² u²`

for the form `q` of any potential. If the form is bounded below, this bounds `q(cos θ · u)`, also on
the domain of the closed form (`RealFormData.norm_sq_le_of_cut`). Let `θₖ → 0` with `|∇θₖ| → 0`
uniformly. Then the kinetic energy of the cut orbitals of a density matrix tends to its kinetic
energy (`DensityMatrix.tendsto_cutKinetic`).
-/

open MeasureTheory Filter Topology UniformSpace
open scoped ENNReal ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

/-- A function `cos θ` with compact support and `|∇θ|² ≤ B`. -/
structure IsCosCutoff (θ : R3 → ℝ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  isTest : IsTest fun x => Real.cos (θ x)
  grad_le : ∀ x, ∑ a, partialDeriv a θ x ^ 2 ≤ B

/-- Cutoffs `cos θₖ` with `θₖ = 0` on large balls and `|∇θₖ| → 0` uniformly. -/
lemma exists_cosCutoff : ∃ (θ : ℕ → R3 → ℝ) (B : ℕ → ℝ), (∀ k, IsCosCutoff (θ k) (B k)) ∧
    (∀ R : ℝ, ∀ᶠ k in atTop, ∀ x, ‖x‖ ≤ R → θ k x = 0) ∧ Tendsto B atTop (𝓝 0) := by
  let β : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩
  let α : R3 → ℝ := fun x => Real.pi / 2 * (1 - β x)
  have hα : ContDiff ℝ ∞ α := contDiff_const.mul (contDiff_const.sub β.contDiff)
  have hc : HasCompactSupport fun x => Real.cos (α x) :=
    .intro β.hasCompactSupport.isCompact fun x hx => by
      simp [α, image_eq_zero_of_notMem_tsupport hx]
  have hd : ∀ a x, x ∉ tsupport β → partialDeriv a α x = 0 := fun a x hx => by
    have : partialDeriv a (fun y => α y - Real.pi / 2) x = 0 :=
      partialDeriv_eq_zero_of_notMem (isClosed_tsupport β)
        (fun y hy => by simp [α, image_eq_zero_of_notMem_tsupport hy]) a x hx
    rwa [partialDeriv, fderiv_sub_const] at this
  obtain ⟨C, hC⟩ := (HasCompactSupport.intro (f := fun x => ∑ a, partialDeriv a α x ^ 2)
    β.hasCompactSupport.isCompact fun x hx => by simp [hd _ x hx]).exists_bound_of_continuous
    (continuous_finsetSum _ fun a _ => (contDiff_partialDeriv hα a).continuous.pow 2)
  have hk : ∀ k : ℕ, (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := fun k => by positivity
  refine ⟨fun k x => α (((k : ℝ) + 1)⁻¹ • x), fun k => (((k : ℝ) + 1)⁻¹) ^ 2 * C,
    fun k => ⟨hα.comp (contDiff_const_smul _), ⟨Real.contDiff_cos.comp (hα.comp
      (contDiff_const_smul _)), hc.comp_smul (hk k).ne'⟩, fun x => ?_⟩, fun R => ?_, ?_⟩
  · simp only [partialDeriv_comp_smul, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC _)) (sq_nonneg _)
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R] with k hR x hx
    have : β (((k : ℝ) + 1)⁻¹ • x) = 1 := β.one_of_mem_closedBall <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hk k).le,
        inv_mul_le_iff₀ (by positivity)]
      change _ ≤ ((k : ℝ) + 1) * 1
      linarith
    simp [α, this]
  · simpa [one_div] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).mul_const C

/-- The gradient of `cos θ · f` for a function `f` with gradient `g`. -/
def cutGradient (θ f : R3 → ℝ) (g : Fin 3 → R3 → ℝ) (a : Fin 3) (x : R3) : ℝ :=
  Real.cos (θ x) * g a x + partialDeriv a (fun y => Real.cos (θ y)) x * f x

lemma partialDeriv_cos {θ : R3 → ℝ} (h : ContDiff ℝ ∞ θ) (a : Fin 3) (x : R3) :
    partialDeriv a (fun y => Real.cos (θ y)) x = -Real.sin (θ x) * partialDeriv a θ x := by
  simp [partialDeriv, fderiv_cos (h.differentiable (by simp) x)]

lemma partialDeriv_sin {θ : R3 → ℝ} (h : ContDiff ℝ ∞ θ) (a : Fin 3) (x : R3) :
    partialDeriv a (fun y => Real.sin (θ y)) x = Real.cos (θ x) * partialDeriv a θ x := by
  simp [partialDeriv, fderiv_sin (h.differentiable (by simp) x)]

namespace IsCosCutoff

variable {θ f : R3 → ℝ} {B : ℝ} {g : Fin 3 → R3 → ℝ} (h : IsCosCutoff θ B)
include h

lemma isLocalH1 (hf : IsLocalH1 Set.univ f g) :
    IsLocalH1 Set.univ (fun x => Real.cos (θ x) * f x) (cutGradient θ f g) :=
  (IsLocalH1.of_contDiff h.isTest.smooth).mul isOpen_univ hf

lemma hasCompactSupport : HasCompactSupport fun x => Real.cos (θ x) * f x :=
  h.isTest.compact.mul_right

lemma sum_sq_le (x : R3) :
    ∑ a, cutGradient θ f g a x ^ 2 ≤ ∑ a, g a x ^ 2 + B * f x ^ 2 := by
  calc _ ≤ ∑ a, (g a x ^ 2 + partialDeriv a θ x ^ 2 * f x ^ 2) := Finset.sum_le_sum fun a _ => by
        rw [cutGradient, partialDeriv_cos h.smooth]
        linear_combination sq_nonneg (Real.sin (θ x) * g a x +
          Real.cos (θ x) * (partialDeriv a θ x * f x)) + (g a x ^ 2 +
          partialDeriv a θ x ^ 2 * f x ^ 2) * Real.sin_sq_add_cos_sq (θ x)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        gcongr
        exact h.grad_le x

end IsCosCutoff

/-! ## The form after a cutoff -/

lemma SemiboundedForm.testEmbedding_ae (d : SemiboundedForm) (u : d.Test) :
    d.testEmbedding u =ᵐ[volume] d.fn u := (d.fn_test u).memLp.coeFn_toLp

/-- The bound on test functions. -/
lemma SemiboundedForm.exists_cut_test (d : SemiboundedForm) {θ : R3 → ℝ} {B : ℝ}
    (h : IsCosCutoff θ B) (u : d.Test) : ∃ w : d.Test,
      d.fn w = (fun x => Real.cos (θ x) * d.fn u x) ∧
      ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 + B / 2 * ‖d.testEmbedding u‖ ^ 2 := by
  have hu := d.fn_test u
  have hs : ContDiff ℝ ∞ fun x => Real.sin (θ x) := Real.contDiff_sin.comp h.smooth
  let c : d.Test := ⟨fun x => Real.cos (θ x) * d.fn u x, h.isTest.smooth.mul hu.smooth,
    hu.compact.mul_left⟩
  let s : d.Test := ⟨fun x => Real.sin (θ x) * d.fn u x, hs.mul hu.smooth, hu.compact.mul_left⟩
  refine ⟨c, rfl, ?_⟩
  have hpt : ∀ x, formDensity d.v (-d.shift) (d.fn c) (fun i => partialDeriv i (d.fn c)) (d.fn c)
        (fun i => partialDeriv i (d.fn c)) x +
      formDensity d.v (-d.shift) (d.fn s) (fun i => partialDeriv i (d.fn s)) (d.fn s)
        (fun i => partialDeriv i (d.fn s)) x ≤
      formDensity d.v (-d.shift) (d.fn u) (fun i => partialDeriv i (d.fn u)) (d.fn u)
        (fun i => partialDeriv i (d.fn u)) x + B / 2 * d.fn u x ^ 2 := fun x => by
    have e1 : ∀ i, partialDeriv i (d.fn c) x = _ := partialDeriv_mul
      (h.isTest.smooth.differentiable (by simp) x) (hu.smooth.differentiable (by simp) x)
    have e2 : ∀ i, partialDeriv i (d.fn s) x = _ := partialDeriv_mul
      (hs.differentiable (by simp) x) (hu.smooth.differentiable (by simp) x)
    have h1 := mul_le_mul_of_nonneg_right (h.grad_le x) (sq_nonneg (d.fn u x))
    simp only [formDensity, e1, e2, partialDeriv_cos h.smooth, partialDeriv_sin h.smooth,
      Fin.sum_univ_three, show d.fn c x = Real.cos (θ x) * d.fn u x from rfl,
      show d.fn s x = Real.sin (θ x) * d.fn u x from rfl] at h1 ⊢
    linear_combination h1 / 2 + (1 / 2 * ((partialDeriv 0 (d.fn u) x ^ 2 +
      partialDeriv 1 (d.fn u) x ^ 2 + partialDeriv 2 (d.fn u) x ^ 2) + (partialDeriv 0 θ x ^ 2 +
      partialDeriv 1 θ x ^ 2 + partialDeriv 2 θ x ^ 2) * d.fn u x ^ 2) +
      (d.v x - -d.shift) * d.fn u x ^ 2) * Real.sin_sq_add_cos_sq (θ x)
  have hi := fun w : d.Test => (d.integral_testPair w w).1
  have hu2 := hu.memLp.integrable_sq.const_mul (B / 2)
  have h2 := integral_mono ((hi c).add (hi s)) ((hi u).add hu2) hpt
  rw [integral_add' (hi c) (hi s), integral_add' (hi u) hu2, integral_const_mul] at h2
  have h3 : ∀ w : d.Test, ‖w‖ ^ 2 = d.testPair w w := fun w => (real_inner_self_eq_norm_sq w).symm
  have h4 := integral_norm_sq_eq_norm_toLp hu.memLp
  simp only [Real.norm_eq_abs, sq_abs] at h4
  have h5 := sq_nonneg ‖s‖
  rw [h3] at h5
  rw [h3, h3, show ‖d.testEmbedding u‖ ^ 2 = _ from h4.symm]
  linarith! [h2]

/-- The cut functions converge in `L²`. -/
lemma tendsto_cut {θ : ℕ → R3 → ℝ} (h0 : ∀ x, ∀ᶠ k in atTop, θ k x = 0)
    {F : ℕ → Lp ℝ 2 (volume : Measure R3)} {f : Lp ℝ 2 (volume : Measure R3)}
    (hF : ∀ k, F k =ᵐ[volume] fun x => Real.cos (θ k x) * f x) : Tendsto F atTop (𝓝 f) := by
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (L2Limit.of_dominated (Lp.memLp f).norm
    (fun k => Lp.aestronglyMeasurable _) (fun k => (hF k).mono fun x hx => ?_) ?_).tendsto
  · rw [hx, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · filter_upwards [ae_all_iff.2 hF] with x hx
    exact tendsto_const_nhds.congr' ((h0 x).mono fun k hk => by simp [hx, hk])

namespace RealFormData

variable (d : RealFormData)

/-- **The bound in the completed form space.** -/
lemma norm_sq_le_of_cut {θ : R3 → ℝ} {B : ℝ} (h : IsCosCutoff θ B) {y z : Completion d.Test}
    (hz : d.formEmbed z =ᵐ[volume] fun x => Real.cos (θ x) * d.formEmbed y x) :
    ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 + B / 2 * ‖d.formEmbed y‖ ^ 2 := by
  obtain ⟨u, hu⟩ := exists_core_sequence y
  have h1 := d.embedding_tendsto_of_completion hu
  choose w hw hle using fun k => d.exists_cut_test h (u k)
  have h2 : Tendsto (fun k => d.formEmbed (w k)) atTop (𝓝 (d.formEmbed z)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 h1))
    refine Lp.norm_le_norm_of_ae_le ?_
    rw [d.formEmbed_coe]
    filter_upwards [Lp.coeFn_sub (d.testEmbedding (w k)) (d.formEmbed z),
      Lp.coeFn_sub (d.testEmbedding (u k)) (d.formEmbed y), hz, d.testEmbedding_ae (w k),
      d.testEmbedding_ae (u k)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5, hw, ← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  obtain ⟨z', h3, h4⟩ := exists_limit_of_sum_le d.formEmbed (ι := Unit) (w := fun _ => 1)
    (u := fun k _ => (w k : Completion d.Test)) (fun _ => zero_le_one) (fun _ _ => h2)
    ((hu.norm.pow 2).add ((h1.norm.pow 2).const_mul (B / 2))) fun k s => by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        fun _ _ _ => by positivity).trans ?_
      simpa using hle k
  rw [← d.formEmbed_injective (h3 () one_ne_zero)]
  simpa using h4 Finset.univ

/-- The cut functions belong to the form domain. -/
lemma exists_cut_vector {θ f : R3 → ℝ} {B : ℝ} {g : Fin 3 → R3 → ℝ} (h : IsCosCutoff θ B)
    (hf : IsLocalH1 Set.univ f g) : ∃ z : Completion d.Test, d.formEmbed z =
      ((h.isLocalH1 hf).hasH1Gradient h.hasCompactSupport).memLp.toLp _ :=
  (d.domain_of_closureValue _ ((h.isLocalH1 hf).hasClosedFormValue d.locallyIntegrable
    h.hasCompactSupport)).imp fun _ h => h.1

/-- **The inner product with a test function.** A function in the form domain that is locally
bounded and locally in `H¹` need not have compact support here. -/
lemma inner_test {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ} (hf : IsLocalH1 Set.univ f g)
    {y : Completion d.Test} (hy : d.formEmbed y =ᵐ[volume] f) (a : d.Test) :
    ⟪y, a⟫_ℝ =
      ∫ x, formDensity d.v (-d.shift) (d.fn a) (fun i => partialDeriv i (d.fn a)) f g x := by
  obtain ⟨θ, B, h, h0, hB⟩ := exists_cosCutoff
  have ha := d.fn_test a
  choose z hz using fun k => d.exists_cut_vector (h k) hf
  have hz' : ∀ k, d.formEmbed (z k) =ᵐ[volume] fun x => Real.cos (θ k x) * d.formEmbed y x :=
    fun k => by
      rw [hz]
      filter_upwards [MemLp.coeFn_toLp ((h k).isLocalH1 hf |>.hasH1Gradient
        (h k).hasCompactSupport).memLp, hy] with x h1 h2
      rw [h1, h2]
  have h1 : ∀ᶠ k in atTop, ‖z k‖ ≤ √(‖y‖ ^ 2 + 1 / 2 * ‖d.formEmbed y‖ ^ 2) := by
    filter_upwards [hB.eventually (gt_mem_nhds one_pos)] with k hk
    refine Real.le_sqrt_of_sq_le ((d.norm_sq_le_of_cut (h k) (hz' k)).trans ?_)
    gcongr
  refine tendsto_nhds_unique (tendsto_inner_of_injective d.formEmbed d.formEmbed_injective h1
    (tendsto_cut (fun x => (h0 ‖x‖).mono fun k hk => hk x le_rfl) hz') (a : Completion d.Test))
    (tendsto_const_nhds.congr' ?_)
  obtain ⟨R, hR⟩ := ha.compact.isCompact.isBounded.exists_norm_le
  filter_upwards [h0 R] with k hk
  rw [real_inner_comm, d.inner_of_compact (.of_contDiff ha.smooth) ((h k).isLocalH1 hf) ha.compact
    (h k).hasCompactSupport (d.formEmbed_coe a) (hz k)]
  congr 1
  ext x
  by_cases hx : x ∈ tsupport (d.fn a)
  · have := hk x (hR x hx)
    simp [formDensity, cutGradient, partialDeriv_cos (h k).smooth, this]
  · have h1 := fun i => partialDeriv_eq_zero_of_notMem_tsupport hx i
    simp [formDensity, h1, image_eq_zero_of_notMem_tsupport hx]

end RealFormData

/-! ## The energy of the cut orbitals -/

namespace DensityMatrix

variable {N : ℕ} (γ : DensityMatrix ℝ N)

/-- **The kinetic energy of the cut orbitals** tends to the kinetic energy. -/
lemma tendsto_cutKinetic {T : ℝ} {g : ℕ → Fin 3 → R3 → ℝ}
    (hg : ∀ i, γ.occupation i ≠ 0 → HasH1Gradient (γ.orbital i) (g i))
    (hT : HasSum (fun i => γ.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T)
    {θ : ℕ → R3 → ℝ} {B : ℕ → ℝ} (h : ∀ k, IsCosCutoff (θ k) (B k))
    (h0 : ∀ x, ∀ᶠ k in atTop, θ k x = 0) {M : ℝ} (hB : ∀ k, B k ≤ M) :
    (∀ k, Summable fun i => γ.occupation i *
      (1 / 2 * ∫ x, ∑ a, cutGradient (θ k) (γ.orbital i) (g i) a x ^ 2)) ∧
    Tendsto (fun k => ∑' i, γ.occupation i *
      (1 / 2 * ∫ x, ∑ a, cutGradient (θ k) (γ.orbital i) (g i) a x ^ 2)) atTop (𝓝 T) := by
  simp only [Real.norm_eq_abs, sq_abs] at hT
  let K := fun k i => γ.occupation i *
    (1 / 2 * ∫ x, ∑ a, cutGradient (θ k) (γ.orbital i) (g i) a x ^ 2)
  have hle : ∀ k i x, ∑ a, cutGradient (θ k) (γ.orbital i) (g i) a x ^ 2 ≤
      ∑ a, g i a x ^ 2 + M * γ.orbital i x ^ 2 := fun k i x =>
    ((h k).sum_sq_le x).trans (by gcongr; exact hB k)
  have hm : ∀ k i, γ.occupation i ≠ 0 → AEStronglyMeasurable
      (fun x => ∑ a, cutGradient (θ k) (γ.orbital i) (g i) a x ^ 2) volume := fun k i hi =>
    Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
      (((h k).isTest.smooth.continuous.aestronglyMeasurable.mul
        ((hg i hi).memLp_gradient a).aestronglyMeasurable).add
      (((h k).isTest.partialDeriv a).smooth.continuous.aestronglyMeasurable.mul
        (γ.memLp i hi).aestronglyMeasurable)).pow 2
  have hi1 : ∀ i, γ.occupation i ≠ 0 → Integrable fun x => ∑ a, g i a x ^ 2 := fun i hi =>
    integrable_finsetSum _ fun a _ => ((hg i hi).memLp_gradient a).integrable_sq
  have hi2 : ∀ i, γ.occupation i ≠ 0 → Integrable fun x => M * γ.orbital i x ^ 2 := fun i hi =>
    (γ.memLp i hi).integrable_sq.const_mul M
  have h1 : ∀ k i, 0 ≤ K k i := fun k i => mul_nonneg (γ.occupation_nonneg i)
    (mul_nonneg (by norm_num) (integral_nonneg fun x => by positivity))
  have h2 : ∀ k i, K k i ≤
      γ.occupation i * (1 / 2 * ∫ x, ∑ a, g i a x ^ 2) + γ.occupation i * (M / 2) := fun k i => by
    by_cases hi : γ.occupation i = 0
    · simp [K, hi]
    have h3 := integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      ((hi1 i hi).add (hi2 i hi)) (ae_of_all _ (hle k i))
    have h4 := γ.integral_norm_sq_orbital hi
    simp only [Real.norm_eq_abs, sq_abs] at h4
    rw [integral_add' (hi1 i hi) (hi2 i hi), integral_const_mul, h4] at h3
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (γ.occupation_nonneg i)
  have hs := hT.summable.add (γ.trace.summable.mul_right (M / 2))
  refine ⟨fun k => .of_nonneg_of_le (h1 k) (h2 k) hs, ?_⟩
  rw [← hT.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence hs (fun i => ?_) (.of_forall fun k i => by
    rw [Real.norm_of_nonneg (h1 k i)]; exact h2 k i)
  by_cases hi : γ.occupation i = 0
  · simp [hi]
  refine ((tendsto_integral_of_dominated_convergence _ (fun k => hm k i hi)
    ((hi1 i hi).add (hi2 i hi)) (fun k => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)).const_mul _).const_mul _
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hle k i x
  · refine tendsto_const_nhds.congr' ((h0 x).mono fun k hk => ?_)
    simp [cutGradient, partialDeriv_cos (h k).smooth, hk]

/-- **The potential energy of the cut orbitals** depends only on the density. -/
lemma hasSum_cutPotential {ρ v χ : R3 → ℝ} (hρ : γ.HasDensity ρ) (hc : Continuous ρ)
    (hv : LocallyIntegrable v volume) (hχ : IsTest χ) :
    HasSum (fun i => γ.occupation i * ∫ x, v x * (χ x * γ.orbital i x) ^ 2)
      (∫ x, v x * (χ x ^ 2 * ρ x)) := by
  simp only [← integral_const_mul]
  have hs : ∀ᵐ x, HasSum (fun i => γ.occupation i * (v x * (χ x * γ.orbital i x) ^ 2))
      (v x * (χ x ^ 2 * ρ x)) := hρ.mono fun x hx => by
    rw [← mul_assoc]
    refine (hx.mul_left (v x * χ x ^ 2)).congr_fun fun i => ?_
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have hI : Integrable fun x => v x * (χ x ^ 2 * ρ x) :=
    (hv.integrable_smul_left_of_hasCompactSupport ((hχ.smooth.continuous.pow 2).mul hc)
      (HasCompactSupport.intro hχ.compact.isCompact fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])).congr (ae_of_all _ fun x => mul_comm _ _)
  refine hasSum_integral_of_dominated_convergence (fun i x => ‖γ.occupation i *
    (v x * (χ x * γ.orbital i x) ^ 2)‖) (fun i => ?_) (fun i => ae_of_all _ fun x => le_rfl)
    (hs.mono fun x hx => hx.summable.norm) (hI.norm.congr ?_) hs
  · by_cases hi : γ.occupation i = 0
    · simp [hi, aestronglyMeasurable_const]
    exact (hv.aestronglyMeasurable.mul ((hχ.smooth.continuous.aestronglyMeasurable.mul
      (γ.memLp i hi).aestronglyMeasurable).pow 2)).const_mul _
  · filter_upwards [hs, hρ] with x hx hρx
    have : ∀ i, ‖γ.occupation i * (v x * (χ x * γ.orbital i x) ^ 2)‖ =
        ‖v x * χ x ^ 2‖ * (γ.occupation i * ‖γ.orbital i x‖ ^ 2) := fun i => by
      simp only [norm_mul, norm_pow, Real.norm_of_nonneg (γ.occupation_nonneg i)]
      ring
    simp only [this]
    rw [tsum_mul_left, hρx.tsum_eq, ← mul_assoc, norm_mul, Real.norm_of_nonneg
      (hρx.nonneg fun i => mul_nonneg (γ.occupation_nonneg i) (sq_nonneg _))]

end DensityMatrix

end MolecularGround
