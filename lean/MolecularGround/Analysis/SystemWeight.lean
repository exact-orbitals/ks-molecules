module

public import MolecularGround.Analysis.ConeBarrierEstimate
public import MolecularGround.Analysis.ConeFamily
public import MolecularGround.Analysis.SystemBounds

/-!
# An exponential weight in the electrons that stay

Near a direction `ν` let `w` be in `H²`, at most of the order `e^{-D|X|} |X|^A`, and let
`(H_n - E) w` have the same bound with an exponential weight in the positions `y` of the electrons
that stay. Then `w` has this bound with an exponential weight in `y` too (`exists_fullWeight`).
The proof takes `StayingEstimate` for `φ w` with a cutoff `φ` to the directions near `ν` and the
weights `(D - ε)|X| - δ coneBarrier κ ν X - A log |X|`, and `ε → 0`. So all solutions of a system
on a cone are `e^{-D|X|}` up to a power of `|X|`, with an exponential weight in `y`
(`IsConeSystem.isConeFunction`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Laplacian NNReal ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-- The weight `e^{D|X| + β|y|} |X|^{-A}`. -/
def Division.fullWeight (e : Division n m q) (D A β : ℝ) (x : Config n) : ℝ :=
  Real.exp (D * ‖e.leaving x‖ - A * Real.log ‖e.leaving x‖ + β * ‖e.staying x‖)

lemma Division.measurable_fullWeight (e : Division n m q) (D A β : ℝ) :
    Measurable (e.fullWeight D A β) := by
  have h1 := e.continuous_leaving.norm.measurable
  have h2 := e.continuous_staying.norm.measurable
  exact Real.measurable_exp.comp (((h1.const_mul _).sub
    ((Real.measurable_log.comp h1).const_mul _)).add (h2.const_mul _))

/-- A power of `|X|` is smaller than an exponential. -/
lemma exists_log_le (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ r ≥ 1, A * Real.log r ≤ δ * r + C := by
  have h1 : 0 < δ / (|A| + 1) := by positivity
  refine ⟨|A| * |Real.log (δ / (|A| + 1))|, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have h2 := Real.log_le_sub_one_of_pos (mul_pos h1 hr0)
  rw [Real.log_mul h1.ne' hr0.ne'] at h2
  have h3 : Real.log r ≤ δ / (|A| + 1) * r + |Real.log (δ / (|A| + 1))| := by
    linarith [neg_abs_le (Real.log (δ / (|A| + 1)))]
  have h4 : |A| * (δ / (|A| + 1) * r) ≤ δ * r := by
    have h5 : |A| * (δ / (|A| + 1) * r) = |A| / (|A| + 1) * (δ * r) := by ring
    rw [h5]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  calc A * Real.log r ≤ |A| * Real.log r :=
        mul_le_mul_of_nonneg_right (le_abs_self A) (Real.log_nonneg hr)
    _ ≤ |A| * (δ / (|A| + 1) * r + |Real.log (δ / (|A| + 1))|) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg A)
    _ ≤ _ := by rw [mul_add]; linarith

/-- The derivatives of the exponent with a power of `|X|` are small far away. -/
lemma exists_powerExponent_bound (m : ℕ) (A : ℝ) {δ₀ : ℝ} (h0 : 0 < δ₀) : ∃ R₁ ≥ 1,
    ∀ (κ : ℝ) (ν : Config m), ∃ δ₁ > 0, ∀ ε ∈ Set.Icc 0 δ₁, ∀ δ ∈ Set.Icc 0 δ₁,
      ∀ X : Config m, R₁ ≤ ‖X‖ → ∀ j ∈ Finset.Icc 1 4,
        ‖iteratedFDeriv ℝ j (fun X => barrierExponent κ ν ε δ X - A * Real.log ‖X‖) X‖ ≤
          δ₀ * ‖X‖ ^ (1 - j : ℤ) := by
  choose C hC h2 using exists_norm_iteratedFDeriv_log_norm_le (Config m)
  set M : ℝ := ∑ j ∈ Finset.Icc 1 4, C j with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => hC j
  refine ⟨max 1 (2 * |A| * M / δ₀), le_max_left _ _, fun κ ν => ?_⟩
  obtain ⟨δ₁, hδ₁, h3⟩ := exists_barrierExponent_bound κ ν (half_pos h0)
  refine ⟨δ₁, hδ₁, fun ε hε δ hδ X hX j hj => ?_⟩
  have hr1 : 1 ≤ ‖X‖ := (le_max_left _ _).trans hX
  have hr : 0 < ‖X‖ := by linarith
  have hX0 : X ≠ 0 := norm_pos_iff.1 hr
  have ho : IsOpen ({0}ᶜ : Set (Config m)) := isOpen_compl_singleton
  have c1 : ContDiffAt ℝ j (barrierExponent κ ν ε δ) X :=
    ((contDiffOn_barrierExponent κ ν ε δ X hX0).contDiffAt (ho.mem_nhds hX0)).of_le
      (by exact_mod_cast le_top)
  have c2 : ContDiffAt ℝ j (fun X : Config m => Real.log ‖X‖) X :=
    ((contDiffOn_log_norm X hX0).contDiffAt (ho.mem_nhds hX0)).of_le (by exact_mod_cast le_top)
  have h4 : iteratedFDeriv ℝ j (fun X => barrierExponent κ ν ε δ X - A * Real.log ‖X‖) X =
      iteratedFDeriv ℝ j (barrierExponent κ ν ε δ) X +
        (-A) • iteratedFDeriv ℝ j (fun X : Config m => Real.log ‖X‖) X := by
    have h5 : (fun X => barrierExponent κ ν ε δ X - A * Real.log ‖X‖) =
        barrierExponent κ ν ε δ + fun X => (-A) • Real.log ‖X‖ := by
      funext Y
      simp [sub_eq_add_neg]
    rw [h5, iteratedFDeriv_add_apply c1 (c2.const_smul (-A)),
      iteratedFDeriv_const_smul_apply' c2]
  have hj1 := (Finset.mem_Icc.1 hj).1
  have h5 := h2 j (by omega) X hX0
  have h6 : ‖X‖ ^ (0 - j : ℝ) = ‖X‖⁻¹ * ‖X‖ ^ (1 - j : ℤ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_neg_one, ← Real.rpow_add hr]
    push_cast
    congr 1
    ring
  have hz : 0 ≤ ‖X‖ ^ (1 - j : ℤ) := zpow_nonneg hr.le _
  have h7 : |A| * M * ‖X‖⁻¹ ≤ δ₀ / 2 := by
    have h8 := (le_max_right _ _).trans hX
    rw [div_le_iff₀ h0] at h8
    rw [← div_eq_mul_inv, div_le_iff₀ hr]
    linarith
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_neg]
  calc _ ≤ δ₀ / 2 * ‖X‖ ^ (1 - j : ℤ) + |A| * (M * (‖X‖⁻¹ * ‖X‖ ^ (1 - j : ℤ))) := by
        refine add_le_add (h3 ε hε δ hδ X hX0 j hj) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg A))
        rw [← h6]
        exact h5.trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => hC j) hj) (Real.rpow_nonneg hr.le _))
    _ = (δ₀ / 2 + |A| * M * ‖X‖⁻¹) * ‖X‖ ^ (1 - j : ℤ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hz

/-- A bound for all weights `e^{a - εb}` with small `ε > 0` holds for `ε = 0`. -/
lemma eLpNorm_exp_le_of_forall {μ : Measure (Config n)} {a b : Config n → ℝ} (ha : Measurable a)
    (hb : Measurable b) {v : Config n → ℂ} (hv : AEStronglyMeasurable v μ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {K : ℝ≥0∞} (h : ∀ ε ∈ Set.Ioc 0 δ₁,
      eLpNorm (fun x => Real.exp (a x - ε * b x) • v x) 2 μ ≤ K) :
    eLpNorm (fun x => Real.exp (a x) • v x) 2 μ ≤ K := by
  set ε : ℕ → ℝ := fun k => δ₁ / (k + 1) with hε
  have hε0 : ∀ k, ε k ∈ Set.Ioc 0 δ₁ := fun k =>
    ⟨by positivity, div_le_self hδ₁.le (by linarith [k.cast_nonneg (α := ℝ)])⟩
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa [hε, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ₁
  have m1 : ∀ t : ℝ, AEStronglyMeasurable (fun x => Real.exp (a x - t * b x) • v x) μ := fun t =>
    (Real.measurable_exp.comp (ha.sub (hb.const_mul t))).aestronglyMeasurable.smul hv
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := μ)
    (f := fun k x => Real.exp (a x - ε k * b x) • v x) (fun k => m1 (ε k))
    (fun x => Real.exp (a x - 0 * b x) • v x) (m1 0) (ae_of_all _ fun x => by
      have h3 : Continuous fun t => Real.exp (a x - t * b x) • v x := by fun_prop
      exact (h3.tendsto 0).comp hεt)
  simp only [zero_mul, sub_zero] at hlim
  exact hlim.trans ((liminf_le_liminf (Eventually.of_forall fun k => h (ε k) (hε0 k))).trans
    (liminf_const _).le)

lemma measurable_coneBarrier (κ : ℝ) (ν : Config m) : Measurable (coneBarrier κ ν) := by
  have h4 : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have h5 : Measurable fun X : Config m => ⟪ν, X⟫_ℝ := (innerSL ℝ ν).continuous.measurable
  exact measurable_norm.mul (h4.measurable.comp
    (((measurable_const.sub (h5.mul measurable_norm.inv)).mul_const _).sub_const _))

/-- **A bound with a weight in the electrons that stay.** -/
theorem exists_fullWeight (hS : StayingEstimate) (mol : Molecule) (e : Division n m q)
    {D L A b : ℝ} (hm : 1 ≤ m) (hD : 0 < D) (hA : 0 ≤ A) (hb : 0 < b) {𝒞 : Set (Config m)}
    (h𝒞 : IsDirectionCone 𝒞) {ν : Config m} {κ : ℝ} (hν : ‖ν‖ = 1) (hκ : 0 < κ)
    (hK : unitCap ν κ ⊆ 𝒞) {W l : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    (hW : HasH2Laplacian W g l) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h1 : ∀ ρ < D, MemLp (fun x => e.looseWeight ρ b x • W x) 2 (volume.restrict (e.patch ν t₀)))
    (h2 : MemLp (fun x => e.sharpWeight D A x • W x) 2 (volume.restrict (e.patch ν t₀)))
    (h3 : MemLp (fun x => e.fullWeight D A b x • mol.shifted (L - 1 / 2 * D ^ 2) W l x) 2
      (volume.restrict (e.patch ν t₀))) :
    ∃ β > 0, ∃ t > 0, MemLp (fun x => e.fullWeight D A β x • W x) 2
      (volume.restrict (e.patch ν t)) := by
  set E : ℝ := L - 1 / 2 * D ^ 2 with hE
  obtain ⟨β, hβ, a, ha, δ₀, hδ₀, R₀, hR₀, C, hC⟩ := hS mol n m q e D L 𝒞 (unitCap ν κ) hm hD h𝒞
    (isCompact_unitCap ν κ) hK (b / 2) (half_pos hb)
  obtain ⟨R₁, hR₁, hbound⟩ := exists_powerExponent_bound m A hδ₀
  -- The region.
  set R : ℝ := max R₀ R₁ with hR
  have hRp : 0 < R := by positivity
  set t : ℝ := min t₀ (min (1 / 2) (min κ (min (a ^ 2 / 8) (1 / (2 * R))))) with ht
  have ht0 : 0 < t := by positivity
  have htt : t ≤ t₀ := min_le_left _ _
  have ht1 : t ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have htκ : t ≤ κ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hta : t ≤ a ^ 2 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have htR : t ≤ 1 / (2 * R) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  set Ω := e.patch ν t with hΩ
  have mΩ : MeasurableSet Ω := e.measurableSet_patch
  have geo : ∀ x ∈ Ω, e.leaving x ∈ coneOver (unitCap ν κ) ∧ R ≤ ‖e.leaving x‖ ∧
      ‖e.staying x‖ ≤ a * ‖e.leaving x‖ ∧ 1 ≤ ‖e.leaving x‖ := by
    intro x hx
    obtain ⟨h4, h5, h6, h7⟩ := e.patch_geometry hν ht0 ht1 hx
    have h8 : 0 < ‖e.leaving x‖ := by linarith
    refine ⟨mem_coneOver_unitCap (norm_pos_iff.1 h8) ((mul_le_mul_of_nonneg_right
      (by linarith) h8.le).trans h6), ?_, le_of_sq_le_sq (h7.trans ?_) (by positivity), h4⟩
    · have h9 : 2 * R ≤ t⁻¹ := by
        rw [le_inv_comm₀ (by positivity) ht0, ← one_div]
        exact htR
      linarith [hx.1]
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  obtain ⟨ψ, φ, C₀, hC₀, hφ, -⟩ := exists_isCutoff e ν ht0 (inv_pos.2 ht0)
  change IsCutoff Ω _ C₀ ψ φ at hφ
  obtain ⟨δ₁, hδ₁, hbound⟩ := hbound t ν
  set δ : ℝ := min δ₁ (min D (b / 2 * (t / 8))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδD : δ ≤ D := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b / 2 * (t / 8) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁, hC₁⟩ := hφ.exists_source_le mΩ mol E e (sub_nonneg.2 hδD) hb.le
  obtain ⟨lv, hv, hsrc⟩ := hW.cutoff hφ
  specialize hsrc mol E
  set v : Config n → ℂ := fun x => φ x • W x with hvdef
  set dv : Fin n × Fin 3 → Config n → ℂ := fun i x => φ x • g i x + partialDeriv i φ x • W x
  have hvΩ : ∀ x ∉ Ω, v x = 0 := fun x hx => by
    change φ x • W x = 0
    rw [hφ.eq_zero x hx, zero_smul]
  have hvW : ∀ x, ‖v x‖ ≤ ‖W x‖ := fun x => by
    rw [hvdef, norm_smul, Real.norm_of_nonneg (hφ.nonneg x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ.le_one x)
  have mv := hv.hasH1Gradient.memLp.aestronglyMeasurable
  have mshift := (hW.memLp_shifted (mol := mol) (E := E)).aestronglyMeasurable
  have hmono : ∀ {F : Config n → ℂ}, MemLp F 2 (volume.restrict (e.patch ν t₀)) →
      MemLp F 2 (volume.restrict Ω) := fun hF =>
    hF.mono_measure (Measure.restrict_mono (e.patch_mono ht0 htt) le_rfl)
  -- The norms on the right are finite.
  set P := eLpNorm (fun x => Real.exp ((D - δ) * ‖e.leaving x‖ + b * ‖e.staying x‖) • W x) 2
    (volume.restrict Ω) with hP
  set Q := eLpNorm (fun x => Real.exp ((D - δ) * ‖e.leaving x‖ + b * ‖e.staying x‖) •
    mol.shifted E W l x) 2 (volume.restrict Ω) with hQ
  set S := eLpNorm (fun x => e.fullWeight D A b x • mol.shifted E W l x) 2
    (volume.restrict Ω) with hSdef
  set T := eLpNorm (fun x => e.sharpWeight D A x • W x) 2 (volume.restrict Ω) with hT
  have hPt : P < ⊤ := (hmono (h1 (D - δ) (by linarith))).eLpNorm_lt_top
  have hSt : S < ⊤ := (hmono h3).eLpNorm_lt_top
  have hTt : T < ⊤ := (hmono h2).eLpNorm_lt_top
  have hQt : Q < ⊤ := by
    obtain ⟨M, hM⟩ := exists_log_le A hδ0
    refine lt_of_le_of_lt (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := (Real.exp M).toNNReal)
      (g := fun x => e.fullWeight D A b x • mol.shifted E W l x) ?_ ?_ 2)
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hSt)
    · exact (e.measurable_looseWeight (D - δ) b).aestronglyMeasurable.smul mshift.restrict
    · filter_upwards [ae_restrict_mem mΩ] with x hx
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Division.fullWeight,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le,
        ← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have := hM _ (geo x hx).2.2.2
      linarith
  set M₀ : ℝ≥0 := (Real.exp (D * (2 * t⁻¹))).toNNReal with hM₀
  set K : ℝ≥0∞ := C * (T + (M₀ * (C₁ * (P + Q)) + S)) with hKdef
  have hKt : K < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨hTt,
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top
      ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨hPt, hQt⟩)), hSt⟩⟩)
  have mcut : AEStronglyMeasurable (cutoffSource φ W g) volume := by
    have h4 : cutoffSource φ W g = fun x => mol.shifted E v lv x - φ x • mol.shifted E W l x := by
      funext x
      rw [hsrc, add_sub_cancel_left]
    rw [h4]
    exact (hv.memLp_shifted (mol := mol) (E := E)).aestronglyMeasurable.sub
      (hφ.smooth.continuous.aestronglyMeasurable.smul mshift)
  have mr := e.continuous_leaving.norm.measurable
  have mb : Measurable fun x => coneBarrier t ν (e.leaving x) :=
    (measurable_coneBarrier t ν).comp e.continuous_leaving.measurable
  -- The estimate for one weight.
  have key : ∀ ε ∈ Set.Ioc 0 δ₁, eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖ -
      A * Real.log ‖e.leaving x‖ - δ * coneBarrier t ν (e.leaving x) + β * ‖e.staying x‖ -
        ε * ‖e.leaving x‖) • v x) 2 volume ≤ K := by
    intro ε hε
    set f : Config m → ℝ := fun X => barrierExponent t ν ε δ X - A * Real.log ‖X‖ with hf
    have hfs : ContDiffOn ℝ ∞ f {0}ᶜ := (contDiffOn_barrierExponent t ν ε δ).sub
      (contDiffOn_const.mul contDiffOn_log_norm)
    have hexp : ∀ x, e.exponent D f x = D * ‖e.leaving x‖ - A * Real.log ‖e.leaving x‖ -
        δ * coneBarrier t ν (e.leaving x) - ε * ‖e.leaving x‖ := fun x => by
      simp only [Division.exponent, hf, barrierExponent]
      ring
    have hbar := fun x => mul_nonneg hδ0.le (coneBarrier_nonneg t ν (e.leaving x))
    have hεr := fun x => mul_nonneg hε.1.le (norm_nonneg (e.leaving x))
    have mf : Measurable fun x => e.exponent D f x := by
      simp only [hexp]
      exact (((mr.const_mul _).sub ((Real.measurable_log.comp mr).const_mul _)).sub
        (mb.const_mul _)).sub (mr.const_mul _)
    have mF : Measurable fun x => Real.exp (e.exponent D f x + b / 2 * ‖e.staying x‖) :=
      Real.measurable_exp.comp (mf.add (e.continuous_staying.norm.measurable.const_mul _))
    have hpatch : IsWeightedPatch e (unitCap ν κ) a δ₀ R f v lv dv := by
      refine ⟨hfs, fun j hj X _ hX => hbound ε ⟨hε.1.le, hε.2⟩ δ ⟨hδ0.le, hδ1⟩ X
        ((le_max_right _ _).trans hX) j hj, hv, fun x hx => ?_⟩
      have h4 := geo x (by_contra fun h => hx (hvΩ x h))
      exact ⟨h4.1, h4.2.1, h4.2.2.1⟩
    have hu : MemLp (fun x => Real.exp (e.exponent D f x + b / 2 * ‖e.staying x‖) • v x) 2
        volume := by
      refine memLp_smul_of_le mΩ (hmono (h1 (D - ε) (by linarith [hε.1]))) mF
        mv hvΩ hvW zero_le_one fun x hx => ?_
      rw [abs_of_pos (Real.exp_pos _), one_mul, hexp]
      refine Real.exp_le_exp.2 ?_
      have h4 := mul_nonneg hA (Real.log_nonneg (geo x hx).2.2.2)
      have h5 := mul_nonneg hb.le (norm_nonneg (e.staying x))
      linarith [hbar x]
    have h4 := hC R (le_max_left _ _) f v lv dv hpatch hu
    refine le_trans (le_of_eq ?_) (h4.trans (mul_le_mul_right (add_le_add ?_ ?_) _))
    · congr 1
      funext x
      rw [hexp]
      congr 2
      ring
    · refine eLpNorm_smul_le_of_support mΩ ((Real.measurable_exp.comp mf).aestronglyMeasurable.smul
        mv) hvΩ fun x hx => ?_
      rw [Division.sharpWeight, norm_smul (Real.exp (_ - _)) (W x), norm_smul (Real.exp _) (v x),
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, hexp]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (hvW x) (norm_nonneg _) (Real.exp_pos _).le
      linarith [hbar x, hεr x]
    · have hsum : (fun x => Real.exp (e.exponent D f x + b / 2 * ‖e.staying x‖) •
          mol.shifted E v lv x) =
          (fun x => Real.exp (e.exponent D f x + b / 2 * ‖e.staying x‖) • cutoffSource φ W g x) +
            fun x => Real.exp (e.exponent D f x + b / 2 * ‖e.staying x‖) •
              φ x • mol.shifted E W l x := by
        funext x
        rw [Pi.add_apply, ← smul_add, add_comm (cutoffSource φ W g x), ← hsrc]
      rw [hsum]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
      · refine le_trans ?_ (mul_le_mul_right (hC₁ W l g hW) _)
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (mF.aestronglyMeasurable.smul mcut)
          (ae_of_all _ fun x => ?_) 2
        change ‖Real.exp _ • cutoffSource φ W g x‖ ≤ _
        by_cases hx : x ∉ Ω ∨ x ∈ coneInterior e ν t t⁻¹
        · rw [cutoffSource_eq_zero hφ hx, smul_zero, norm_zero]
          positivity
        push Not at hx
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le,
          ← mul_assoc, ← Real.exp_add, hexp]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have h5 := barrier_exponent_le (e := e) ht0 ht1 hD.le hδ0.le hδD le_rfl (half_pos hb).le
          hδb hx.2
        rw [abs_of_pos (inv_pos.2 ht0)] at h5
        have h6 := mul_nonneg hA (Real.log_nonneg (geo x hx.1).2.2.2)
        linarith [hεr x]
      · refine eLpNorm_smul_le_of_support mΩ (mF.aestronglyMeasurable.smul
          (hφ.smooth.continuous.aestronglyMeasurable.smul mshift)) (fun x hx => by
            rw [hφ.eq_zero x hx, zero_smul]) fun x hx => ?_
        rw [norm_smul (Real.exp _), norm_smul (e.fullWeight D A b x), Division.fullWeight,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, hexp,
          norm_smul (φ x), Real.norm_of_nonneg (hφ.nonneg x)]
        refine mul_le_mul (Real.exp_le_exp.2 ?_)
          (mul_le_of_le_one_left (norm_nonneg _) (hφ.le_one x))
            (mul_nonneg (hφ.nonneg x) (norm_nonneg _)) (Real.exp_pos _).le
        have h5 := mul_nonneg hb.le (norm_nonneg (e.staying x))
        linarith [hbar x, hεr x]
  -- The limit of the weights.
  have hlim := eLpNorm_exp_le_of_forall (a := fun x => D * ‖e.leaving x‖ -
      A * Real.log ‖e.leaving x‖ - δ * coneBarrier t ν (e.leaving x) + β * ‖e.staying x‖)
    (b := fun x => ‖e.leaving x‖) ((((mr.const_mul _).sub
      ((Real.measurable_log.comp mr).const_mul _)).sub (mb.const_mul _)).add
        (e.continuous_staying.norm.measurable.const_mul _)) mr mv hδ₁ key
  refine ⟨β, hβ, t / 8, by positivity, ?_⟩
  have hsub : e.patch ν (t / 8) ⊆ Ω := e.patch_mono (by positivity) (by linarith)
  refine lt_of_le_of_lt (le_trans (le_of_eq (eLpNorm_congr_ae ?_))
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hlim)) hKt
  filter_upwards [ae_restrict_mem (e.measurableSet_patch (ν := ν) (t := t / 8))] with x hx
  have h4 : coneBarrier t ν (e.leaving x) = 0 := coneBarrier_eq_zero ht0
    ((mul_le_mul_of_nonneg_left (norm_leaving_le e x) (by linarith)).trans hx.2)
  have h5 : φ x = 1 := hφ.eq_one x (e.patch_subset_coneInterior ht0
    (e.patch_mono (by positivity) (by linarith) hx))
  simp only [hvdef, h5, one_smul, h4, mul_zero, sub_zero, Division.fullWeight]

/-! ## The system -/

/-- The norm over a union is at most the sum of the norms. -/
lemma eLpNorm_restrict_union_le {f : Config n → ℂ} (hf : AEStronglyMeasurable f volume)
    (s t : Set (Config n)) : eLpNorm f 2 (volume.restrict (s ∪ t)) ≤
      eLpNorm f 2 (volume.restrict s) + eLpNorm f 2 (volume.restrict t) := by
  have m1 : AEStronglyMeasurable f (volume.restrict s + volume.restrict t) :=
    hf.restrict.add_measure hf.restrict
  refine (eLpNorm_mono_measure f (Measure.restrict_union_le s t)).trans ?_
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top m1,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf.restrict,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf.restrict, eLpNorm', eLpNorm', eLpNorm',
    lintegral_add_measure]
  exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)

/-- Near the direction the function is `e^{-D|X|}` up to a power of `|X|` and with an exponential
weight in `y`. -/
def Division.HasFullWeight (e : Division n m q) (ν : Config m) (D : ℝ) (u : Config n → ℂ) : Prop :=
  ∃ β > 0, ∃ A ≥ 0, ∃ t > 0, MemLp (fun x => e.fullWeight D A β x • u x) 2
    (volume.restrict (e.patch ν t))

namespace Division.HasFullWeight

variable {e : Division n m q} {ν : Config m} {D : ℝ} {u v : Config n → ℂ}

/-- Every smaller weight is possible too. -/
lemma exists_of_le (h : e.HasFullWeight ν D u) (hν : ‖ν‖ = 1) : ∃ β₀ > 0, ∃ A₀ ≥ 0, ∃ t₀ > 0,
    t₀ ≤ 1 / 2 ∧ ∀ β ≤ β₀, ∀ A ≥ A₀, ∀ t ∈ Set.Ioc 0 t₀,
      MemLp (fun x => e.fullWeight D A β x • u x) 2 (volume.restrict (e.patch ν t)) := by
  obtain ⟨β₀, hβ₀, A₀, hA₀, t₀, ht₀, h1⟩ := h
  refine ⟨β₀, hβ₀, A₀, hA₀, min t₀ (1 / 2), by positivity, min_le_right _ _,
    fun β hβ A hA t ht => ?_⟩
  have h2 : e.IsBoundedNear ν (e.fullWeight D A₀ β₀) t₀ fun _ => u :=
    ⟨_, fun s _ => (ENNReal.coe_toNNReal h1.eLpNorm_ne_top).ge⟩
  refine ((h2.mono ht.1 (ht.2.trans (min_le_left _ _))).of_le (C := 1)
    (e.measurable_fullWeight _ _ _) (e.measurable_fullWeight _ _ _)
      (fun x _ => Real.exp_pos _) fun x hx => ?_).memLp ⟨ht.1, le_rfl⟩
  have h3 := Real.log_nonneg (e.patch_geometry hν ht.1 (ht.2.trans (min_le_right _ _)) hx).1
  rw [one_mul, abs_of_pos (show 0 < e.fullWeight D A β x from Real.exp_pos _)]
  refine Real.exp_le_exp.2 (add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_right hA h3) _)
    (mul_le_mul_of_nonneg_right hβ (norm_nonneg _)))

lemma zero : e.HasFullWeight ν D fun _ => 0 :=
  ⟨1, one_pos, 0, le_rfl, 1, one_pos, by simp only [smul_zero]; exact MemLp.zero'⟩

lemma add (h1 : e.HasFullWeight ν D u) (h2 : e.HasFullWeight ν D v) (hν : ‖ν‖ = 1) :
    e.HasFullWeight ν D fun x => u x + v x := by
  obtain ⟨β₁, hβ₁, A₁, hA₁, t₁, ht₁, -, h1⟩ := h1.exists_of_le hν
  obtain ⟨β₂, hβ₂, A₂, hA₂, t₂, ht₂, -, h2⟩ := h2.exists_of_le hν
  refine ⟨min β₁ β₂, by positivity, max A₁ A₂, le_max_of_le_left hA₁, min t₁ t₂, by positivity, ?_⟩
  have h3 := (h1 _ (min_le_left β₁ β₂) _ (le_max_left A₁ A₂) (min t₁ t₂)
    ⟨by positivity, min_le_left _ _⟩).add (h2 _ (min_le_right β₁ β₂) _ (le_max_right A₁ A₂)
      (min t₁ t₂) ⟨by positivity, min_le_right _ _⟩)
  refine h3.ae_eq (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, smul_add]

lemma sum {ι : Type*} {s : Finset ι} {w : ι → Config n → ℂ} (hν : ‖ν‖ = 1)
    (h : ∀ i ∈ s, e.HasFullWeight ν D (w i)) :
    e.HasFullWeight ν D fun x => ∑ i ∈ s, w i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hν

/-- The factors of the sources change only the power of `|X|`. -/
lemma sourceFactor {𝒞 : Set (Config m)} (h𝒞 : IsDirectionCone 𝒞) (hν : ‖ν‖ = 1) (hν𝒞 : ν ∈ 𝒞)
    {d : ℕ} {S : Config m → Config q → ℂ} (hS : IsSourceFactor 𝒞 d S)
    (h : e.HasFullWeight ν D u) :
    e.HasFullWeight ν D fun x => S (e.leaving x) (e.staying x) * u x := by
  obtain ⟨κ, hκ, hκ', hcone, hcap, -⟩ := h𝒞.exists_near hν hν𝒞
  obtain ⟨β₀, hβ₀, A₀, hA₀, t₀, ht₀, ht₀', h1⟩ := h.exists_of_le hν
  obtain ⟨N, f, g, hf, hg, hSe⟩ := hS
  choose C p hC using fun j => (hg j).2
  choose M hM using fun j => (isCompact_unitCap ν κ).exists_bound_of_continuousOn
    ((hf j).1.continuousOn.mono hcap)
  choose G hG0 hG using fun j => exists_pow_le_exp (p j) (half_pos hβ₀)
  set t := min t₀ κ with ht
  have ht0 : 0 < t := by positivity
  have hX : ∀ x ∈ e.patch ν t, 1 ≤ ‖e.leaving x‖ ∧ e.leaving x ∈ 𝒞 ∧
      ‖e.leaving x‖⁻¹ • e.leaving x ∈ unitCap ν κ := by
    intro x hx
    have h2 := e.patch_geometry hν ht0 ((min_le_left _ _).trans ht₀') hx
    have h3 : 0 < ‖e.leaving x‖ := by linarith [h2.1]
    have h4 : (1 - κ) * ‖e.leaving x‖ ≤ ⟪ν, e.leaving x⟫_ℝ :=
      (mul_le_mul_of_nonneg_right (by linarith [min_le_right t₀ κ]) h3.le).trans h2.2.2.1
    refine ⟨h2.1, hcone _ (norm_pos_iff.1 h3) h4, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3.ne']
    · rw [inner_smul_right, le_inv_mul_iff₀ h3]
      linarith
  have hbound : ∀ x ∈ e.patch ν t, ‖S (e.leaving x) (e.staying x)‖ ≤
      (∑ j, |M j| * (|C j| * (G j * Real.exp (β₀ / 2)))) *
        (‖e.leaving x‖ ^ d * Real.exp (β₀ / 2 * ‖e.staying x‖)) := by
    intro x hx
    obtain ⟨h2, h3, h4⟩ := hX x hx
    have h5 : 0 < ‖e.leaving x‖ := by linarith
    rw [hSe _ h3, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    have h6 : f j (e.leaving x) = ‖e.leaving x‖ ^ d * f j (‖e.leaving x‖⁻¹ • e.leaving x) := by
      rw [← (hf j).2 _ h5 _ (hcap h4), smul_smul, mul_inv_cancel₀ h5.ne', one_smul]
    have h7 : ‖f j (e.leaving x)‖ ≤ ‖e.leaving x‖ ^ d * |M j| := by
      rw [h6, norm_mul, norm_pow, norm_norm]
      exact mul_le_mul_of_nonneg_left ((hM j _ h4).trans (le_abs_self _)) (by positivity)
    have h8 : ‖g j (e.staying x)‖ ≤
        |C j| * (G j * Real.exp (β₀ / 2) * Real.exp (β₀ / 2 * ‖e.staying x‖)) := by
      refine (hC j _).trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
      refine (hG j _ (by positivity)).trans (le_of_eq ?_)
      rw [mul_add, mul_one, Real.exp_add, mul_assoc]
    rw [norm_smul]
    refine (mul_le_mul h7 h8 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  set H : ℝ := ∑ j, |M j| * (|C j| * (G j * Real.exp (β₀ / 2))) with hH
  have h2 := h1 β₀ le_rfl A₀ le_rfl t ⟨ht0, min_le_left _ _⟩
  have mΩ : MeasurableSet (e.patch ν t) := e.measurableSet_patch
  have mS : AEStronglyMeasurable (fun x => S (e.leaving x) (e.staying x))
      (volume.restrict (e.patch ν t)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ mΩ
    refine ContinuousOn.congr (f := fun x => ∑ j, f j (e.leaving x) • g j (e.staying x)) ?_
      fun x hx => hSe _ (hX x hx).2.1 _
    exact continuousOn_finsetSum _ fun j _ => (((hf j).1.continuousOn).comp
      e.continuous_leaving.continuousOn fun x hx => (hX x hx).2.1).smul
        ((hg j).1.comp e.continuous_staying).continuousOn
  have mu : AEStronglyMeasurable u (volume.restrict (e.patch ν t)) := by
    have h3 := ((e.measurable_fullWeight D A₀ β₀).inv.aestronglyMeasurable
      (μ := volume.restrict (e.patch ν t))).smul h2.aestronglyMeasurable
    refine h3.congr (ae_of_all _ fun x => ?_)
    change (e.fullWeight D A₀ β₀ x)⁻¹ • e.fullWeight D A₀ β₀ x • u x = u x
    rw [smul_smul, inv_mul_cancel₀ (show e.fullWeight D A₀ β₀ x ≠ 0 from (Real.exp_pos _).ne'),
      one_smul]
  refine ⟨β₀ / 2, half_pos hβ₀, A₀ + d, by positivity, t, ht0, ?_⟩
  refine (h2.const_smul H).mono ((e.measurable_fullWeight _ _ _).aestronglyMeasurable.smul
    (mS.mul mu)) ?_
  filter_upwards [ae_restrict_mem mΩ] with x hx
  have h3 := hbound x hx
  have h4 : 0 < ‖e.leaving x‖ := by linarith [(hX x hx).1]
  have h5 : e.fullWeight D (A₀ + d) (β₀ / 2) x *
      (‖e.leaving x‖ ^ d * Real.exp (β₀ / 2 * ‖e.staying x‖)) = e.fullWeight D A₀ β₀ x := by
    rw [fullWeight, fullWeight, ← Real.exp_log (pow_pos h4 d), Real.log_pow, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    ring
  have h6 : 0 ≤ H := Finset.sum_nonneg fun j _ => by have := hG0 j; positivity
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_mul,
    Real.norm_of_nonneg (show 0 ≤ e.fullWeight D (A₀ + d) (β₀ / 2) x from (Real.exp_pos _).le),
    Real.norm_of_nonneg (show 0 ≤ e.fullWeight D A₀ β₀ x from (Real.exp_pos _).le),
    Real.norm_of_nonneg h6, ← h5]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    (show 0 ≤ e.fullWeight D (A₀ + d) (β₀ / 2) x from (Real.exp_pos _).le)).trans
      (le_of_eq (by ring))

end Division.HasFullWeight

variable {mol : Molecule} {e : Division n m q} {D L : ℝ} {𝒞 : Set (Config m)} {ι : Type}
  {grade : ι → ℕ} {lower : ι → Finset ι} {S : ι → ι → ℕ → Config m → Config q → ℂ}
  {v : ι → Config n → ℂ}

/-- **The bounds of a system with a weight in `y`.** -/
theorem IsConeSystem.hasFullWeight (hWI : WeightedIdentity) (hS : StayingEstimate)
    (h : IsConeSystem mol e D L 𝒞 grade lower S v) {ν : Config m} (hν : ‖ν‖ = 1) (hν𝒞 : ν ∈ 𝒞)
    (i : ι) : e.HasFullWeight ν D (v i) := by
  obtain ⟨κ, hκ, hκ', hcone, hcap, -⟩ := h.cone.exists_near hν hν𝒞
  induction hg : grade i using Nat.strong_induction_on generalizing i with
  | _ N ih =>
    have h1 := Division.HasFullWeight.sum (e := e) (D := D) (s := lower i) hν fun i' hi' =>
      Division.HasFullWeight.sum (s := Finset.range (grade i - grade i')) hν fun k hk =>
        (ih _ (hg ▸ h.grade_lt i i' hi') i' rfl).sourceFactor h.cone hν hν𝒞
          (h.factor i i' hi' k (Finset.mem_range.1 hk))
    set f : Config n → ℂ := fun x => ∑ i' ∈ lower i, ∑ k ∈ Finset.range (grade i - grade i'),
      S i i' k (e.leaving x) (e.staying x) * v i' x with hf
    obtain ⟨β₀, hβ₀, A₀, hA₀, t₀, ht₀, ht₀', h1⟩ := h1.exists_of_le hν
    have hm : 0 < m := h.leaving_pos
    obtain ⟨b, hb, A, h2⟩ := h.hasBounds hWI hν hν𝒞 i
    have h3 := h2 (a := (⟨0, hm⟩, 0)) (b := (⟨0, hm⟩, 1)) (by simp) 0
    obtain ⟨⟨t₁, ht₁, h4⟩, t₂, ht₂, h5⟩ := h3
    set t := min t₀ (min t₁ t₂) with ht
    have ht0 : 0 < t := by positivity
    have htt : t ≤ t₀ := min_le_left _ _
    -- The function near the direction.
    have hP : ∀ {F G : Config n → ℂ} {θ θ' : Config n → ℝ} {t' : ℝ}, 0 < t' → t' ≤ t →
        Measurable θ → Measurable θ' → (∀ x, 0 < θ x) →
        (∀ x ∈ e.patch ν t', F x = G x) →
        (∃ C, ∀ x, 1 ≤ ‖e.leaving x‖ → |θ' x| ≤ C * θ x) →
        MemLp (fun x => θ x • F x) 2 (volume.restrict (e.patch ν t)) →
        MemLp (fun x => θ' x • G x) 2 (volume.restrict (e.patch ν t')) := by
      intro F G θ θ' t' ht' htt' hθ hθ' h0 hFG ⟨C, hC⟩ hF
      have h8 : e.IsBoundedNear ν θ t fun _ => F :=
        ⟨_, fun s _ => (ENNReal.coe_toNNReal hF.eLpNorm_ne_top).ge⟩
      refine (((h8.mono ht' htt').of_le hθ hθ' (fun x _ => h0 x) fun x hx => hC x
        (e.patch_geometry hν ht' (htt'.trans (htt.trans ht₀')) hx).1).congr
          fun s _ x hx => hFG x hx).memLp ⟨ht', le_rfl⟩
    have hf1 := h1 β₀ le_rfl A₀ le_rfl t ⟨ht0, htt⟩
    have hf2 : MemLp f 2 (volume.restrict (e.patch ν t)) := by
      obtain ⟨M, hM⟩ := exists_log_le A₀ h.rate_pos
      have h8 := hP (G := f) (θ' := fun _ => 1) ht0 le_rfl (e.measurable_fullWeight D A₀ β₀)
        measurable_const (fun x => Real.exp_pos _) (fun x _ => rfl) ⟨Real.exp M, fun x hx => ?_⟩ hf1
      · simpa only [one_smul] using h8
      · rw [abs_one, Division.fullWeight, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have := hM _ hx
        have : 0 ≤ β₀ * ‖e.staying x‖ := by positivity
        linarith
    obtain ⟨W, l, g, hW, h6⟩ := (h.equation i).exists_localized e ν ht0 hf2
    have h7 := exists_fullWeight hS mol e (L := L) (A := max A₀ A) (b := min b β₀) h.leaving_pos
      h.rate_pos (hA₀.trans (le_max_left _ _)) (by positivity) h.cone hν hκ hcap hW
        (t₀ := t / 4) (by positivity) ?_ ?_ ?_
    · obtain ⟨β, hβ, t', ht', h7⟩ := h7
      refine ⟨β, hβ, max A₀ A, hA₀.trans (le_max_left _ _), min t' (t / 4), by positivity, ?_⟩
      refine MemLp.ae_eq ?_ (h7.mono_measure (Measure.restrict_mono
        (e.patch_mono (by positivity) (min_le_left t' (t / 4))) le_rfl))
      filter_upwards [ae_restrict_mem e.measurableSet_patch] with x hx
      rw [(h6 x (e.patch_mono (by positivity) (min_le_right t' (t / 4)) hx)).1]
    · intro ρ hρ
      refine hP (F := v i) (θ := e.looseWeight ρ b) (by positivity) (by linarith)
        (e.measurable_looseWeight _ _) (e.measurable_looseWeight _ _) (fun x => Real.exp_pos _)
        (fun x hx => (h6 x hx).1.symm) ⟨1, fun x _ => ?_⟩
        (((h4 ρ hρ).mono ht0 ((min_le_right _ _).trans (min_le_left _ _))).memLp ⟨ht0, le_rfl⟩)
      rw [one_mul, abs_of_pos (show 0 < e.looseWeight ρ (min b β₀) x from Real.exp_pos _)]
      exact Real.exp_le_exp.2 (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
    · refine hP (F := v i) (θ := e.sharpWeight D A) (by positivity) (by linarith)
        (e.measurable_sharpWeight _ _) (e.measurable_sharpWeight _ _) (fun x => Real.exp_pos _)
        (fun x hx => (h6 x hx).1.symm) ⟨1, fun x hx => ?_⟩
        ((h5.mono ht0 ((min_le_right _ _).trans (min_le_right _ _))).memLp ⟨ht0, le_rfl⟩)
      rw [one_mul, abs_of_pos (show 0 < e.sharpWeight D (max A₀ A) x from Real.exp_pos _)]
      exact Real.exp_le_exp.2 (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg hx)) _)
    · refine hP (F := f) (θ := e.fullWeight D A₀ β₀) (by positivity) (by linarith)
        (e.measurable_fullWeight _ _ _) (e.measurable_fullWeight _ _ _) (fun x => Real.exp_pos _)
        (fun x hx => (h6 x hx).2.symm) ⟨1, fun x hx => ?_⟩ hf1
      rw [one_mul, abs_of_pos (show 0 < e.fullWeight D (max A₀ A) (min b β₀) x from
        Real.exp_pos _)]
      exact Real.exp_le_exp.2 (add_le_add (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hx)) _)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))

/-- **The solutions of a system on a cone are `e^{-D|X|}` up to a power of `|X|`.** -/
theorem IsConeSystem.isConeFunction (hWI : WeightedIdentity) (hS : StayingEstimate)
    (h : IsConeSystem mol e D L 𝒞 grade lower S v) (i : ι) : IsConeFunction e D 𝒞 (v i) := by
  obtain ⟨g, hg⟩ := (h.equation i).memH1
  have mv := hg.memLp.aestronglyMeasurable
  refine ⟨⟨g, hg⟩, fun K hK hKc => ?_⟩
  have mθ : ∀ w, AEStronglyMeasurable (fun x => Real.exp (D * ‖e.leaving x‖ +
      w * ‖e.staying x‖) • v i x) volume := fun w =>
    (e.measurable_looseWeight D w).aestronglyMeasurable.smul mv
  obtain ⟨b, hb, hloose⟩ := h.weight i K hK hKc
  obtain ⟨k₁, hk₁⟩ := hKc.isBounded.exists_norm_le
  refine hKc.induction_on (p := fun s => ∃ w > 0, ∃ B C, HasPolynomialBound e D s (v i) w B C)
    ⟨1, one_pos, 0, 0, fun l _ => by simp⟩ (fun s t hst ⟨w, hw, B, C, ht⟩ => ⟨w, hw, B, C,
      fun l hl => ?_⟩) ?_ fun X₀ hX₀ => ?_
  · have h1 : {x | Real.exp (-l) • e.leaving x ∈ s} ⊆ {x | Real.exp (-l) • e.leaving x ∈ t} :=
      fun x hx => hst hx
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono h1 le_rfl)).trans (ht l hl)
  · rintro s t ⟨w₁, hw₁, B₁, C₁, h1⟩ ⟨w₂, hw₂, B₂, C₂, h2⟩
    refine ⟨min w₁ w₂, by positivity, max B₁ B₂, |C₁| + |C₂|, fun l hl => ?_⟩
    have h3 : ∀ {w B C : ℝ} {s : Set (Config m)}, min w₁ w₂ ≤ w → B ≤ max B₁ B₂ →
        HasPolynomialBound e D s (v i) w B C →
        eLpNorm (fun x => Real.exp (D * ‖e.leaving x‖ + min w₁ w₂ * ‖e.staying x‖) • v i x) 2
          (volume.restrict {x | Real.exp (-l) • e.leaving x ∈ s}) ≤
            ENNReal.ofReal (|C| * Real.exp (max B₁ B₂ * l)) := by
      intro w B C s hw hB hs
      refine (eLpNorm_mono (mθ _).restrict fun x => ?_).trans ((hs l hl).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right hB hl)) (Real.exp_pos _).le (abs_nonneg _))))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))) (norm_nonneg _)
    have h4 : {x : Config n | Real.exp (-l) • e.leaving x ∈ s ∪ t} =
        {x | Real.exp (-l) • e.leaving x ∈ s} ∪ {x | Real.exp (-l) • e.leaving x ∈ t} := rfl
    rw [h4, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_restrict_union_le (mθ _) _ _).trans (add_le_add
      (h3 (min_le_left _ _) (le_max_left _ _) h1) (h3 (min_le_right _ _) (le_max_right _ _) h2))
  -- One direction.
  have hX0 : 0 < ‖X₀‖ := norm_pos_iff.2 fun h0 =>
    (h.cone.separated X₀ (hK hX₀)).1 ⟨0, h.leaving_pos⟩ (by rw [h0, pos_zero])
  set ν : Config m := ‖X₀‖⁻¹ • X₀ with hνdef
  have hν : ‖ν‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hX0.ne']
  obtain ⟨β, hβ, A, hA, t, ht, ht', h1⟩ := (h.hasFullWeight hWI hS hν
    (h.cone.smul_mem _ (inv_pos.2 hX0) _ (hK hX₀)) i).exists_of_le hν
  set U : Set (Config m) := {X | (1 - t / 2) * ‖X‖ < ⟪ν, X⟫_ℝ} with hU
  have hUo : IsOpen U := isOpen_lt (continuous_const.mul continuous_norm)
    (continuous_const.inner continuous_id)
  have hXU : X₀ ∈ U := by
    change (1 - t / 2) * ‖X₀‖ < ⟪ν, X₀⟫_ℝ
    rw [hνdef, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hX0.ne', one_mul]
    nlinarith
  refine ⟨K ∩ U, inter_mem_nhdsWithin K (hUo.mem_nhds hXU), min β (b / 2), by positivity, A, ?_⟩
  set ρ : ℝ := b * t / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set P := eLpNorm (fun x => e.fullWeight D A β x • v i x) 2 (volume.restrict (e.patch ν t))
  set Q := eLpNorm (fun x => Real.exp ((D - ρ) * ‖e.leaving x‖ + b * ‖e.staying x‖) • v i x) 2
    (volume.restrict {x | e.leaving x ∈ coneOver K})
  have hP : P ≠ ⊤ := (h1 β le_rfl A le_rfl t ⟨ht, le_rfl⟩).eLpNorm_ne_top
  have hQ : Q ≠ ⊤ := (hloose ρ hρ0).eLpNorm_ne_top
  refine ⟨Real.exp (A * |Real.log k₁|) * P.toReal + Real.exp (ρ * t⁻¹) * Q.toReal, fun l hl => ?_⟩
  set F : Config n → ℂ := fun x => Real.exp (D * ‖e.leaving x‖ +
    min β (b / 2) * ‖e.staying x‖) • v i x with hF
  set Z : Set (Config n) := {x | Real.exp (-l) • e.leaving x ∈ K ∩ U} with hZ
  have mZ : MeasurableSet Z := (hKc.isClosed.measurableSet.inter hUo.measurableSet).preimage
    (e.continuous_leaving.measurable.const_smul (Real.exp (-l)))
  have mΩ : MeasurableSet (e.patch ν t) := e.measurableSet_patch
  have hZX : ∀ x ∈ Z, ‖e.leaving x‖ ≤ k₁ * Real.exp l ∧ e.leaving x ∈ coneOver K ∧
      (1 - t / 2) * ‖e.leaving x‖ < ⟪ν, e.leaving x⟫_ℝ := by
    intro x hx
    have h2 : e.leaving x = Real.exp l • Real.exp (-l) • e.leaving x := by
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    refine ⟨?_, ⟨_, Real.exp_pos l, _, hx.1, h2⟩, ?_⟩
    · rw [h2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hk₁ _ hx.1) (Real.exp_pos _).le
    · have h3 : (1 - t / 2) * ‖Real.exp (-l) • e.leaving x‖ <
        ⟪ν, Real.exp (-l) • e.leaving x⟫_ℝ := hx.2
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, real_inner_smul_right] at h3
      refine lt_of_mul_lt_mul_left (lt_of_le_of_lt (le_of_eq ?_) h3) (Real.exp_pos (-l)).le
      ring
  have hk0 : 0 < k₁ := hX0.trans_le (hk₁ X₀ hX₀)
  -- Near the direction.
  have hN : eLpNorm F 2 (volume.restrict (Z ∩ e.patch ν t)) ≤
      (Real.exp (A * (|Real.log k₁| + l))).toNNReal * P := by
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (g := fun x => e.fullWeight D A β x • v i x)
      (mθ _).restrict ?_ 2) (mul_le_mul_right (eLpNorm_mono_measure _
        (Measure.restrict_mono Set.inter_subset_right le_rfl)) _)
    filter_upwards [ae_restrict_mem (mZ.inter mΩ)] with x hx
    have h2 := (e.patch_geometry hν ht ht' hx.2).1
    have h3 : Real.log ‖e.leaving x‖ ≤ |Real.log k₁| + l := by
      refine (Real.log_le_log (by linarith) (hZX x hx.1).1).trans ?_
      rw [Real.log_mul hk0.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith [le_abs_self (Real.log k₁)]
    rw [norm_smul, norm_smul, Division.fullWeight, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h3 hA
    have h5 := mul_le_mul_of_nonneg_right (min_le_left β (b / 2)) (norm_nonneg (e.staying x))
    linarith
  -- Elsewhere.
  have hE : eLpNorm F 2 (volume.restrict (Z \ e.patch ν t)) ≤
      (Real.exp (ρ * t⁻¹)).toNNReal * Q := by
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x =>
      Real.exp ((D - ρ) * ‖e.leaving x‖ + b * ‖e.staying x‖) • v i x) (mθ _).restrict ?_ 2)
        (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono
          (fun x (hx : x ∈ Z \ e.patch ν t) => (hZX x hx.1).2.1) le_rfl)) _)
    filter_upwards [ae_restrict_mem (mZ.diff mΩ)] with x hx
    have h2 := (hZX x hx.1).2.2
    have hr := norm_nonneg (e.leaving x)
    have hs := norm_nonneg (e.staying x)
    have h3 : ρ * ‖e.leaving x‖ ≤ ρ * t⁻¹ + b / 2 * ‖e.staying x‖ := by
      by_cases h4 : t⁻¹ ≤ ‖x‖
      · have h5 : ⟪ν, e.leaving x⟫_ℝ < (1 - t) * ‖x‖ := by
          by_contra h
          exact hx.2 ⟨h4, not_lt.1 h⟩
        have h6 := mul_le_mul_of_nonneg_left (e.norm_le_add x) (by linarith : 0 ≤ 1 - t)
        have h7 : t / 2 * ‖e.leaving x‖ ≤ ‖e.staying x‖ := by nlinarith
        have h8 := mul_le_mul_of_nonneg_left h7 (half_pos hb).le
        have h9 : 0 ≤ ρ * t⁻¹ := by positivity
        have h10 : ρ * ‖e.leaving x‖ = b / 2 * (t / 2 * ‖e.leaving x‖) := by
          rw [hρ]
          ring
        linarith
      · have h5 := mul_le_mul_of_nonneg_left ((norm_leaving_le e x).trans (not_le.1 h4).le) hρ0.le
        have h6 : 0 ≤ b / 2 * ‖e.staying x‖ := by positivity
        linarith
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right (min_le_right β (b / 2)) hs
    linarith
  have h2 : eLpNorm F 2 (volume.restrict Z) ≤ eLpNorm F 2 (volume.restrict (Z ∩ e.patch ν t)) +
      eLpNorm F 2 (volume.restrict (Z \ e.patch ν t)) := by
    conv_lhs => rw [← Set.inter_union_sdiff Z (e.patch ν t)]
    exact eLpNorm_restrict_union_le (mθ _) _ _
  refine h2.trans ((add_le_add hN hE).trans ?_)
  have h3 : ∀ {c : ℝ} {N : ℝ≥0∞}, 0 ≤ c → N ≠ ⊤ →
      (c.toNNReal : ℝ≥0∞) * N = ENNReal.ofReal (c * N.toReal) := fun hc hN => by
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hN, ENNReal.ofReal]
  rw [h3 (Real.exp_pos _).le hP, h3 (Real.exp_pos _).le hQ,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 1 ≤ Real.exp (A * l) := Real.one_le_exp (by positivity)
  rw [mul_add A, Real.exp_add, add_mul]
  refine add_le_add (le_of_eq (by ring)) (le_mul_of_one_le_right (by positivity) h4)

end MolecularGround
