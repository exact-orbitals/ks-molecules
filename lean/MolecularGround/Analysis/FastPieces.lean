module

public import MolecularGround.Analysis.AverageBounds
public import MolecularGround.Analysis.LocalTests
public import MolecularGround.Analysis.ScaleFamily

/-!
# Continued solutions on parts of the region

A continuation of `Ψ(κx, y)` in the scale `κ` on an open set of configurations, which solves the
continued equation there for a set of slopes, is a piece (`IsFastPiece`). Countably many pieces that
cover the region for every slope give one function with all properties of `IsFastContinuation`
(`exists_isFastContinuation`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {j : Fin n} {D : ℝ} {Ψ : Config n → ℂ} {W : ℝ → Config n → ℂ}

/-- The left side of the equation of `IsContinuedSolution` before the integration, for the test
function `η`. -/
def fastIntegrand (D : ℝ) (j : Fin n) (t : ℝ) (W u : Config n → ℂ)
    (g : Fin n × Fin 3 → Config n → ℂ) (η : Config n → ℝ) (x : Config n) : ℂ :=
  1 / 2 * ∑ p : Fin n × Fin 3,
    (if p.1 = j then 1 else ((1 - t * Complex.I) ^ 2)⁻¹) * (partialDeriv p η x * g p x) +
      (W x + (1 / 2 * D ^ 2 : ℝ)) * (η x * u x)

/-- `V` is a continuation of `Ψ(κx, y)` on `A`. For the slopes `t` in `S`, the function at the scale
`1 - it` solves the continued equation with the energy `W t` on `A`. -/
structure IsFastPiece (D : ℝ) (j : Fin n) (Ψ : Config n → ℂ) (W : ℝ → Config n → ℂ)
    (A : Set (Config n)) (O : Set ℂ) (S : Set ℝ) (V : ℂ → Config n → ℂ) : Prop where
  isOpen : IsOpen A
  family : IsScaleFamily j Ψ A O V
  mem : ∀ t ∈ S, 1 - t * Complex.I ∈ O
  solution : ∀ t ∈ S, ∃ g, HasH1Gradient (V (1 - t * Complex.I)) g ∧
    ∀ η : Config n → ℝ, IsTest η → tsupport η ⊆ A →
      ∫ x, fastIntegrand D j t (W t) (V (1 - t * Complex.I)) g η x = 0

lemma fastIntegrand_add {t : ℝ} {W u : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    {η η' : Config n → ℝ} (hη : IsTest η) (hη' : IsTest η') (x : Config n) :
    fastIntegrand D j t W u g (fun x => η x + η' x) x =
      fastIntegrand D j t W u g η x + fastIntegrand D j t W u g η' x := by
  have h1 : ∀ p, partialDeriv p (fun x => η x + η' x) x =
      partialDeriv p η x + partialDeriv p η' x := fun p => by
    simp only [partialDeriv]
    rw [fderiv_fun_add (hη.smooth.differentiable (by simp) x)
      (hη'.smooth.differentiable (by simp) x)]
    rfl
  simp only [fastIntegrand, h1, Complex.ofReal_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- The integrand is integrable if `W` is bounded on a set that contains the support. -/
lemma integrable_fastIntegrand {t : ℝ} {W u : Config n → ℂ} {g : Fin n × Fin 3 → Config n → ℂ}
    (h : HasH1Gradient u g) {R : Set (Config n)} (hR : IsOpen R)
    (hW : AEStronglyMeasurable W (volume.restrict R)) {M : ℝ} (hM : ∀ x ∈ R, ‖W x‖ ≤ M)
    {η : Config n → ℝ} (hη : IsTest η) (hs : tsupport η ⊆ R) :
    Integrable (fastIntegrand D j t W u g η) := by
  have i1 : ∀ {f : Config n → ℂ}, MemLp f 2 volume → ∀ {b : Config n → ℝ}, IsTest b →
      Integrable fun x => (b x : ℂ) * f x := fun hf b hb => by
    simpa only [Complex.real_smul] using L2Limit.integrable_smul hb.memLp hf
  refine Integrable.add ((integrable_finsetSum _ fun p _ =>
    (i1 (h.memLp_gradient p) (hη.partialDeriv p)).const_mul _).const_mul _) ?_
  have h1 : (fun x => (W x + (1 / 2 * D ^ 2 : ℝ)) * (η x * u x)) =
      R.indicator fun x => (W x + (1 / 2 * D ^ 2 : ℝ)) * (η x * u x) := by
    refine (indicator_eq_self.2 fun x hx => hs (subset_tsupport η fun h => hx ?_)).symm
    simp [h]
  rw [h1, integrable_indicator_iff hR.measurableSet]
  refine Integrable.bdd_mul (c := M + ‖((1 / 2 * D ^ 2 : ℝ) : ℂ)‖) (i1 h.memLp hη).integrableOn
    (hW.add aestronglyMeasurable_const) ?_
  filter_upwards [ae_restrict_mem hR.measurableSet] with x hx
  exact (norm_add_le _ _).trans (by gcongr; exact hM x hx)

variable {mol : Molecule} {c C : ℝ} {ι : Type*} [Countable ι] {A : ι → Set (Config n)}
  {O : ι → Set ℂ} {S : ι → Set ℝ} {V : ι → ℂ → Config n → ℂ}

/-- **The solution in the region.** -/
lemma exists_isContinuedSolution (hC : 1 ≤ C) (h : ∀ i, IsFastPiece D j Ψ W (A i) (O i) (S i) (V i))
    {t : ℝ} (hcover : ∀ x ∈ fastRegion j c C t, ∃ i, t ∈ S i ∧ x ∈ A i)
    (hWm : AEStronglyMeasurable (W t) (volume.restrict (fastRegion j c C t)))
    (hW : ∀ x ∈ fastRegion j c C t, ‖W t x + (mol.totalCharge / ‖pos x j‖ : ℝ)‖ ≤
      C * (1 / ‖others j x‖ + 1 / ‖pos x j‖ ^ 2)) {u : Config n → ℂ}
    (hu : ∀ i, t ∈ S i → ∀ᵐ x, x ∈ A i → u x = V i (1 - t * Complex.I) x) :
    ∃ g, IsContinuedSolution mol D j c C t u g (W t) := by
  classical
  -- the gradients of the pieces are parts of one function
  let κ := {i // t ∈ S i}
  choose g hg heq using fun i : κ => (h i).solution t i.2
  obtain ⟨G, hG⟩ := exists_glue (μ := volume) (A := fun i : κ => A i)
    (f := fun i x p => g i p x) (fun _ _ => 0) fun i i' => by
      have h1 := (h i).family.ae_eq (h i').family ((h i).mem t i.2) ((h i').mem t i'.2)
      have h2 := fun p => (hg i).ae_eq_of_ae_eq_on (hg i') ((h i).isOpen.inter (h i').isOpen)
        (h1.mono fun x hx hxA => hx hxA.1 hxA.2) p
      filter_upwards [ae_all_iff.2 h2] with x hx h3 h4
      exact funext fun p => hx p ⟨h3, h4⟩
  have hGp : ∀ i : κ, ∀ p, ∀ᵐ x, x ∈ A i → G x p = g i p x := fun i p =>
    (hG i).mono fun x hx hxA => congrFun (hx hxA) p
  have hR := isOpen_fastRegion (j := j) (c := c) (C := C) (t := t)
  have hbd : ∀ x ∈ fastRegion j c C t, ‖W t x‖ ≤ C * (1 + 1) + |mol.totalCharge| := fun x hx => by
    have h1 : 1 ≤ ‖pos x j‖ := hC.trans hx.1.le
    have h2 : 1 ≤ ‖others j x‖ := by nlinarith [hx.2.1]
    have h3 := hW x hx
    have h4 : ‖W t x‖ ≤ ‖W t x + (mol.totalCharge / ‖pos x j‖ : ℝ)‖ +
        ‖((mol.totalCharge / ‖pos x j‖ : ℝ) : ℂ)‖ := by
      simpa using norm_sub_le (W t x + (mol.totalCharge / ‖pos x j‖ : ℝ))
        ((mol.totalCharge / ‖pos x j‖ : ℝ) : ℂ)
    refine h4.trans (add_le_add (h3.trans ?_) ?_)
    · gcongr
      · exact div_le_one_of_le₀ h2 (norm_nonneg _)
      · exact div_le_one_of_le₀ (one_le_pow₀ h1) (by positivity)
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg (pos x j))]
      exact div_le_self (abs_nonneg _) h1
  have htest : ∀ {η : Config n → ℝ}, ∀ p, ∀ x ∉ tsupport η, η x = 0 ∧ partialDeriv p η x = 0 :=
    fun p x hx => ⟨image_eq_zero_of_notMem_tsupport hx,
      image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_partialDeriv _ p h)⟩
  refine ⟨fun p x => G x p, ?_, fun η hη hs p => ?_, hWm, hW, fun η hη hs => ?_⟩
  · intro K hK hKR p
    refine hK.induction_on (p := fun s => MemLp (fun x => G x p) 2 (volume.restrict s)) ?_ ?_ ?_ ?_
    · rw [Measure.restrict_empty]
      exact memLp_measure_zero
    · exact fun s s' hs h => h.mono_measure (Measure.restrict_mono hs le_rfl)
    · exact fun s s' h1 h2 => (h1.add_measure h2).mono_measure (Measure.restrict_union_le s s')
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := hcover x (hKR hx)
      refine ⟨A i, mem_nhdsWithin_of_mem_nhds ((h i).isOpen.mem_nhds hxi), ?_⟩
      refine (memLp_congr_ae ?_).2 (((hg ⟨i, hi⟩).memLp_gradient p).restrict (A i))
      exact (ae_restrict_iff' (h i).isOpen.measurableSet).2 (hGp ⟨i, hi⟩ p)
  · refine (IsTest.induction_on_cover (P := fun η =>
      Integrable (fun x => partialDeriv p η x • u x) ∧ Integrable (fun x => η x • G x p) ∧
      ∫ x, partialDeriv p η x • u x = -∫ x, η x • G x p) ?_ ?_ ?_ hη hs).2.2
    · have h1 : partialDeriv p (fun _ : Config n => (0 : ℝ)) = 0 := by
        funext x
        simp [partialDeriv]
      simp [h1]
    · rintro η η' h1 h2 ⟨i1, i2, i3⟩ ⟨i1', i2', i3'⟩
      have h3 : ∀ x, partialDeriv p (fun x => η x + η' x) x =
          partialDeriv p η x + partialDeriv p η' x := fun x => by
        simp only [partialDeriv]
        rw [fderiv_fun_add (h1.smooth.differentiable (by simp) x)
          (h2.smooth.differentiable (by simp) x)]
        rfl
      simp only [h3, add_smul]
      refine ⟨i1.add i1', i2.add i2', ?_⟩
      rw [integral_add i1 i1', integral_add i2 i2', i3, i3', neg_add]
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := hcover x hx
      refine ⟨A i, (h i).isOpen, hxi, fun η h1 h2 => ?_⟩
      have h3 := hg ⟨i, hi⟩
      have e1 : (fun x => partialDeriv p η x • V i (1 - t * Complex.I) x) =ᵐ[volume]
          fun x => partialDeriv p η x • u x := by
        filter_upwards [hu i hi] with y hy
        by_cases hyA : y ∈ A i
        · rw [hy hyA]
        · rw [(htest p y fun h => hyA (h2 h)).2, zero_smul, zero_smul]
      have e2 : (fun x => η x • g ⟨i, hi⟩ p x) =ᵐ[volume] fun x => η x • G x p := by
        filter_upwards [hGp ⟨i, hi⟩ p] with y hy
        by_cases hyA : y ∈ A i
        · rw [hy hyA]
        · rw [(htest p y fun h => hyA (h2 h)).1, zero_smul, zero_smul]
      refine ⟨(L2Limit.integrable_smul (h1.partialDeriv p).memLp h3.memLp).congr e1,
        (L2Limit.integrable_smul h1.memLp (h3.memLp_gradient p)).congr e2, ?_⟩
      rw [← integral_congr_ae e1, ← integral_congr_ae e2]
      exact h3.weak η h1 p
  · refine (IsTest.induction_on_cover (P := fun η => Integrable (fastIntegrand D j t (W t) u
      (fun p x => G x p) η) ∧ ∫ x, fastIntegrand D j t (W t) u (fun p x => G x p) η x = 0)
      ?_ ?_ ?_ hη hs).2
    · have h1 : fastIntegrand D j t (W t) u (fun p x => G x p) (fun _ => 0) = fun _ => 0 := by
        funext x
        simp [fastIntegrand, partialDeriv]
      simp [h1]
    · rintro η η' h1 h2 ⟨i1, i2⟩ ⟨i1', i2'⟩
      have h3 : fastIntegrand D j t (W t) u (fun p x => G x p) (fun x => η x + η' x) = fun x =>
          fastIntegrand D j t (W t) u (fun p x => G x p) η x +
            fastIntegrand D j t (W t) u (fun p x => G x p) η' x :=
        funext fun x => fastIntegrand_add h1 h2 x
      rw [h3]
      refine ⟨i1.add i1', ?_⟩
      rw [integral_add i1 i1', i2, i2', add_zero]
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := hcover x hx
      refine ⟨A i ∩ fastRegion j c C t, (h i).isOpen.inter hR, ⟨hxi, hx⟩, fun η h1 h2 => ?_⟩
      have h3 := hg ⟨i, hi⟩
      have e1 : fastIntegrand D j t (W t) (V i (1 - t * Complex.I)) (g ⟨i, hi⟩) η =ᵐ[volume]
          fastIntegrand D j t (W t) u (fun p x => G x p) η := by
        filter_upwards [hu i hi, hG ⟨i, hi⟩] with y hy hy'
        by_cases hyA : y ∈ A i
        · simp only [fastIntegrand, hy hyA, hy' hyA]
        · have h4 : y ∉ tsupport η := fun h => hyA (h2 h).1
          simp only [fastIntegrand, (htest · y h4)]
          simp [image_eq_zero_of_notMem_tsupport h4]
      refine ⟨(integrable_fastIntegrand h3 hR hWm hbd h1
        (h2.trans inter_subset_right)).congr e1, ?_⟩
      rw [← integral_congr_ae e1]
      exact heq ⟨i, hi⟩ η h1 (h2.trans inter_subset_left)

lemma lintegral_biUnion_finset_le {X κ : Type*} [MeasurableSpace X] {μ : Measure X} (F : Finset κ)
    (B : κ → Set X) (f : X → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ F, B i, f x ∂μ ≤ ∑ i ∈ F, ∫⁻ x in B i, f x ∂μ := by
  rw [← F.sum_coe_sort, ← tsum_fintype (L := .unconditional _)]
  refine (lintegral_mono_set (iUnion₂_subset fun i hi => ?_)).trans
    (lintegral_iUnion_le (fun i : F => B i) f)
  exact subset_iUnion (fun i : F => B i) ⟨i, hi⟩

/-- The shell of all configurations with the electrons other than `j` at the common radius `ρ`. -/
def fastShell (j : Fin n) (ρ : ℝ) : Set (Config n) := {x | ρ ≤ ‖others j x‖ ∧ ‖others j x‖ ≤ 2 * ρ}

/-- **Pieces that cover the region give the continuation.** For every shell, finitely many pieces
with the bound `hbound` are enough. -/
theorem exists_isFastContinuation (hC : 1 ≤ C)
    (h : ∀ i, IsFastPiece D j Ψ W (A i) (O i) (S i) (V i))
    (hcover : ∀ t, ∀ x ∈ fastRegion j c C t, ∃ i, t ∈ S i ∧ x ∈ A i)
    (hWm : ∀ t, AEStronglyMeasurable (W t) (volume.restrict (fastRegion j c C t)))
    (hW : ∀ t, ∀ x ∈ fastRegion j c C t, ‖W t x + (mol.totalCharge / ‖pos x j‖ : ℝ)‖ ≤
      C * (1 / ‖others j x‖ + 1 / ‖pos x j‖ ^ 2))
    (hzero : ∀ ρ ≥ 1, eLpNorm (fun x => Real.exp (D * ‖x‖) • Ψ x) 2
      (volume.restrict {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ρ}) ≤
        ENNReal.ofReal (Real.exp (C * ρ ^ (1 / 3 : ℝ))))
    (hbound : ∀ t, ∀ ρ ≥ 1, ∃ F : Finset ι, (∀ i ∈ F, t ∈ S i) ∧
      fastRegion j c C t ∩ fastShell j ρ ⊆ ⋃ i ∈ F, A i ∧
      ∑ i ∈ F, ∫⁻ x in A i ∩ fastShell j ρ,
        ‖Real.exp (D * ‖others j x‖) • V i (1 - t * Complex.I) x‖ₑ ^ 2 ≤
          ENNReal.ofReal (Real.exp (C * ρ ^ (1 / 3 : ℝ) + C * (1 + |t|) ^ C)) ^ 2) :
    ∃ u, IsFastContinuation mol D j c C Ψ u := by
  classical
  have hglue : ∀ κ : ℂ, ∃ g : Config n → ℂ, (κ = 1 → g = Ψ) ∧
      ∀ i, κ ∈ O i → ∀ᵐ x, x ∈ A i → g x = V i κ x := fun κ => by
    by_cases hκ : κ = 1
    · subst hκ
      refine ⟨Ψ, fun _ => rfl, fun i _ => ?_⟩
      filter_upwards [(h i).family.real.self_of_nhds] with x hx hxA
      rw [← Complex.ofReal_one, hx hxA, stretch_one]
    · obtain ⟨g, hg⟩ := exists_glue (μ := volume) (A := fun i : {i // κ ∈ O i} => A i)
        (f := fun i => V i κ) (fun _ => 0) fun i i' =>
          (h i).family.ae_eq (h i').family i.2 i'.2
      exact ⟨g, fun h => absurd h hκ, fun i hi => hg ⟨i, hi⟩⟩
  choose U hU1 hU using hglue
  let u : ℝ → Config n → ℂ := fun t => U (1 - t * Complex.I)
  have hu : ∀ t i, t ∈ S i → ∀ᵐ x, x ∈ A i → u t x = V i (1 - t * Complex.I) x :=
    fun t i hi => hU _ i ((h i).mem t hi)
  have hm : ∀ t, AEStronglyMeasurable (u t) (volume.restrict (fastRegion j c C t)) := fun t => by
    have h1 : AEStronglyMeasurable (u t) (volume.restrict (⋃ i : {i // t ∈ S i}, A i)) := by
      refine aestronglyMeasurable_iUnion_iff.2 fun i => ?_
      refine (((h i).family.memLp _ ((h i).mem t i.2)).aestronglyMeasurable.restrict).congr ?_
      refine (ae_restrict_iff' (h i).isOpen.measurableSet).2 ?_
      filter_upwards [hu t i i.2] with x hx hxA using (hx hxA).symm
    refine h1.mono_measure (Measure.restrict_mono (fun x hx => ?_) le_rfl)
    obtain ⟨i, hi, hxi⟩ := hcover t x hx
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  refine ⟨u, ⟨?_, hzero, hm, fun t ρ hρ => ?_, fun t => ?_, ?_⟩⟩
  · have h1 : u 0 = Ψ := hU1 _ (by simp)
    rw [h1]
  · obtain ⟨F, h1, h2, h3⟩ := hbound t ρ hρ
    refine ennreal_le_of_sq_le ?_
    have h4 : Continuous fun x : Config n => Real.exp (D * ‖others j x‖) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_others.norm)
    have h5 : AEStronglyMeasurable (fun x => Real.exp (D * ‖others j x‖) • u t x)
        (volume.restrict (fastRegion j c C t ∩ fastShell j ρ)) :=
      (h4.aestronglyMeasurable.smul (hm t)).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)
    change eLpNorm _ 2 (volume.restrict (fastRegion j c C t ∩ fastShell j ρ)) ^ 2 ≤ _
    rw [eLpNorm_two_sq h5]
    refine le_trans ?_ h3
    calc _ ≤ ∫⁻ x in ⋃ i ∈ F, A i ∩ fastShell j ρ,
          ‖Real.exp (D * ‖others j x‖) • u t x‖ₑ ^ 2 := by
          refine lintegral_mono_set fun x hx => ?_
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h2 hx)
          exact mem_iUnion₂.2 ⟨i, hi, hxi, hx.2⟩
      _ ≤ ∑ i ∈ F, ∫⁻ x in A i ∩ fastShell j ρ,
          ‖Real.exp (D * ‖others j x‖) • u t x‖ₑ ^ 2 := lintegral_biUnion_finset_le _ _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun i hi => lintegral_congr_ae ?_
          have h6 := ae_restrict_of_ae (s := A i ∩ fastShell j ρ) (hu t i (h1 i hi))
          have h7 : ∀ᵐ x ∂(volume.restrict (A i)), x ∈ A i :=
            ae_restrict_mem (h i).isOpen.measurableSet
          filter_upwards [h6, ae_mono (Measure.restrict_mono inter_subset_left le_rfl) h7]
            with x h8 h9
          rw [h8 h9]
  · obtain ⟨g, hg⟩ := exists_isContinuedSolution hC h (hcover t) (hWm t) (hW t) (hu t)
    exact ⟨g, W t, hg⟩
  · intro K Q b hK _ hQK hb hbK
    have h1 : ∀ κ ∈ Q, 1 - ((-κ.im / κ.re : ℝ) : ℂ) * Complex.I = κ / κ.re := fun κ hκ => by
      have h2 : (κ.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hQK κ hκ).1.ne'
      rw [eq_div_iff h2]
      push_cast
      rw [sub_mul, one_mul]
      field_simp
      conv_rhs => rw [← Complex.re_add_im κ]
      ring
    refine (IsScaleFamily.differentiableOn_integral (fun i => (h i).isOpen) (fun i => (h i).family)
      (fun i κ hκ => hU κ i hκ) hK (Q := Q) (fun κ hκ => ⟨(hQK κ hκ).1, fun x hx => ?_⟩) hb
      hbK).congr fun κ hκ => ?_
    · obtain ⟨i, hi, hxi⟩ := hcover _ _ ((hQK κ hκ).2 x hx)
      exact ⟨i, h1 κ hκ ▸ (h i).mem _ hi, hxi⟩
    · simp only [atScale, u, h1 κ hκ]

end MolecularGround
