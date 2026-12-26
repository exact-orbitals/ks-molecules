module

public import MolecularGround.Analysis.Translations
public import MolecularGround.Analysis.StayingWeight

/-!
# Averages over the electrons that leave

For a test function `ζ` of the positions `X` of the electrons that leave, the average
`∫ ζ(X) u(X, y) dX` is a function of the positions `y` of the electrons that stay
(`Division.average`). It is in `H²` if `u` is (`Division.hasH2Laplacian_average`). For the
translates `ζ(X - a)` the averages are the slices of a translation average of `u`, so the integral
over `a` of the squares of their norms is controlled (`Division.integral_average_translate`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

namespace Division

variable {n m q : ℕ} (e : Division n m q)

lemma join_add (X X' : Config m) (y y' : Config q) :
    e.join (X + X') (y + y') = e.join X y + e.join X' y' := by
  ext ⟨j, a⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  cases i <;> simp [join]

lemma join_smul (r : ℝ) (X : Config m) (y : Config q) :
    e.join (r • X) (r • y) = r • e.join X y := by
  ext ⟨j, a⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  cases i <;> simp [join]

/-- The two parts of a configuration as a linear isometry. -/
def joinL : WithLp 2 (Config m × Config q) ≃ₗᵢ[ℝ] Config n where
  toFun p := e.join p.fst p.snd
  invFun x := WithLp.toLp 2 (e.leaving x, e.staying x)
  map_add' p p' := e.join_add _ _ _ _
  map_smul' r p := e.join_smul _ _ _
  left_inv p := by
    simp only [leaving_join, staying_join]
    rfl
  right_inv x := e.join_leaving_staying x
  norm_map' p := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖e.join p.fst p.snd‖ ^ 2 = _
    rw [e.norm_sq_eq, leaving_join, staying_join]

/-- Lebesgue measure is the product of the measures of the two parts. -/
lemma measurePreserving_join :
    MeasurePreserving fun p : Config m × Config q => e.join p.1 p.2 :=
  e.joinL.measurePreserving.comp (WithLp.volume_preserving_toLp (Config m) (Config q))

/-- The electrons that leave moved by `z`. -/
def shift : Config m →L[ℝ] Config n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => e.join z 0
      map_add' := fun z z' => by simpa using e.join_add z z' 0 0
      map_smul' := fun r z => by simpa using e.join_smul r z 0 }

lemma shift_apply (z : Config m) : e.shift z = e.join z 0 := rfl

lemma join_eq_add_shift (X z : Config m) (y : Config q) :
    e.join (X + z) y = e.join X y + e.shift z := by
  have h := e.join_add X z y 0
  rwa [add_zero] at h

/-- The sum over all coordinates, split into the two parts. -/
lemma sum_coordinates {M : Type*} [AddCommMonoid M] (f : Fin n × Fin 3 → M) :
    ∑ p, f p = (∑ p : Fin m × Fin 3, f (e (.inl p.1), p.2)) +
      ∑ p : Fin q × Fin 3, f (e (.inr p.1), p.2) := by
  rw [Fintype.sum_prod_type, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]

lemma leaving_single_inl (p : Fin m × Fin 3) :
    e.leaving (EuclideanSpace.single (e (.inl p.1), p.2) 1) = EuclideanSpace.single p 1 := by
  ext ⟨i, a⟩
  simp [leaving, select, Prod.ext_iff]

lemma staying_single_inl (p : Fin m × Fin 3) :
    e.staying (EuclideanSpace.single (e (.inl p.1), p.2) 1) = 0 := by
  ext ⟨i, a⟩
  simp [staying, select]

lemma leaving_single_inr (p : Fin q × Fin 3) :
    e.leaving (EuclideanSpace.single (e (.inr p.1), p.2) 1) = 0 := by
  ext ⟨i, a⟩
  simp [leaving, select]

lemma staying_single_inr (p : Fin q × Fin 3) :
    e.staying (EuclideanSpace.single (e (.inr p.1), p.2) 1) = EuclideanSpace.single p 1 := by
  ext ⟨i, a⟩
  simp [staying, select, Prod.ext_iff]

section Derivatives

variable {ζ : Config m → ℝ} {η : Config q → ℝ}

lemma partialDeriv_leaving_inl (hζ : ContDiff ℝ ∞ ζ) (p : Fin m × Fin 3) (x : Config n) :
    partialDeriv (e (.inl p.1), p.2) (fun x => ζ (e.leaving x)) x =
      partialDeriv p ζ (e.leaving x) := by
  rw [partialDeriv, fderiv_leaving hζ, leaving_single_inl]
  rfl

lemma partialDeriv_leaving_inr (hζ : ContDiff ℝ ∞ ζ) (p : Fin q × Fin 3) (x : Config n) :
    partialDeriv (e (.inr p.1), p.2) (fun x => ζ (e.leaving x)) x = 0 := by
  rw [partialDeriv, fderiv_leaving hζ, leaving_single_inr, map_zero]

lemma partialDeriv_staying_inl (hη : ContDiff ℝ ∞ η) (p : Fin m × Fin 3) (x : Config n) :
    partialDeriv (e (.inl p.1), p.2) (fun x => η (e.staying x)) x = 0 := by
  rw [partialDeriv, fderiv_staying hη, staying_single_inl, map_zero]

lemma partialDeriv_staying_inr (hη : ContDiff ℝ ∞ η) (p : Fin q × Fin 3) (x : Config n) :
    partialDeriv (e (.inr p.1), p.2) (fun x => η (e.staying x)) x =
      partialDeriv p η (e.staying x) := by
  rw [partialDeriv, fderiv_staying hη, staying_single_inr]
  rfl

lemma laplacian_leaving (hζ : ContDiff ℝ ∞ ζ) (x : Config n) :
    Δ (fun x => ζ (e.leaving x)) x = Δ ζ (e.leaving x) := by
  rw [laplacian_eq_sum_partialDeriv (contDiff_leaving hζ), laplacian_eq_sum_partialDeriv hζ,
    e.sum_coordinates]
  simp only [funext (partialDeriv_leaving_inl e hζ _), funext (partialDeriv_leaving_inr e hζ _),
    partialDeriv_leaving_inl e (contDiff_partialDeriv hζ _)]
  simp [partialDeriv]

lemma laplacian_staying (hη : ContDiff ℝ ∞ η) (x : Config n) :
    Δ (fun x => η (e.staying x)) x = Δ η (e.staying x) := by
  rw [laplacian_eq_sum_partialDeriv (contDiff_staying hη), laplacian_eq_sum_partialDeriv hη,
    e.sum_coordinates]
  simp only [funext (partialDeriv_staying_inl e hη _), funext (partialDeriv_staying_inr e hη _),
    partialDeriv_staying_inr e (contDiff_partialDeriv hη _)]
  simp [partialDeriv]

/-- The product of test functions of the two parts. -/
lemma isTest_mul (hζ : IsTest ζ) (hη : IsTest η) :
    IsTest fun x => ζ (e.leaving x) * η (e.staying x) := by
  refine ⟨(contDiff_leaving hζ.smooth).mul (contDiff_staying hη.smooth), ?_⟩
  have h1 : IsCompact ((fun p : Config m × Config q => e.join p.1 p.2) ''
      (tsupport ζ ×ˢ tsupport η)) := by
    refine (hζ.compact.isCompact.prod hη.compact.isCompact).image ?_
    exact e.joinL.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)
  refine HasCompactSupport.intro h1 fun x hx => ?_
  by_contra h
  refine hx ⟨(e.leaving x, e.staying x), ⟨subset_tsupport _ (left_ne_zero_of_mul h),
    subset_tsupport _ (right_ne_zero_of_mul h)⟩, e.join_leaving_staying x⟩

lemma laplacian_mul (hζ : ContDiff ℝ ∞ ζ) (hη : ContDiff ℝ ∞ η) (x : Config n) :
    Δ (fun x => ζ (e.leaving x) * η (e.staying x)) x =
      ζ (e.leaving x) * Δ η (e.staying x) + Δ ζ (e.leaving x) * η (e.staying x) := by
  have h1 := laplacian_smul_eq (contDiff_leaving (e := e) hζ) (contDiff_staying (e := e) hη) x
  simp only [smul_eq_mul, laplacian_leaving e hζ, laplacian_staying e hη, e.sum_coordinates,
    partialDeriv_leaving_inr e hζ, partialDeriv_staying_inl e hη] at h1
  simpa using h1

end Derivatives

section Average

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ζ : Config m → ℝ}
  {u : Config n → F}

/-- The average of `u` over the positions of the electrons that leave, with the weight `ζ`. -/
def average (ζ : Config m → ℝ) (u : Config n → F) (y : Config q) : F :=
  ∫ X, ζ X • u (e.join X y)

lemma integrable_join {f : Config n → F} (hf : Integrable f) :
    Integrable (fun p : Config m × Config q => f (e.join p.1 p.2)) (volume.prod volume) ∧
      ∫ y, ∫ X, f (e.join X y) = ∫ x, f x := by
  have h1 : Integrable (fun p : Config m × Config q => f (e.join p.1 p.2)) (volume.prod volume) :=
    e.measurePreserving_join.integrable_comp_of_integrable hf
  refine ⟨h1, ?_⟩
  rw [← integral_prod_symm _ h1]
  have h2 := integral_map e.measurePreserving_join.aemeasurable (f := f)
    (by rw [e.measurePreserving_join.map_eq]; exact hf.aestronglyMeasurable)
  rw [e.measurePreserving_join.map_eq] at h2
  exact h2.symm

omit [InnerProductSpace ℝ F] in
lemma aestronglyMeasurable_join (hu : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (fun p : Config m × Config q => u (e.join p.1 p.2))
      (volume.prod volume) :=
  hu.comp_measurePreserving e.measurePreserving_join

/-- Averages are in `L²`, and for almost every `y` they are integrals of integrable functions. -/
lemma memLp_average (hζ : IsTest ζ) (hu : MemLp u 2 volume) :
    (∀ᵐ y, Integrable fun X => ζ X • u (e.join X y)) ∧ MemLp (e.average ζ u) 2 volume ∧
      ∃ C, 0 ≤ C ∧ ∀ v : Config n → F, MemLp v 2 volume →
        ∫ y, ‖e.average ζ v y‖ ^ 2 ≤ C * ∫ x, ‖v x‖ ^ 2 := by
  have hi : Integrable ζ := hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact
  obtain ⟨B, hB⟩ := hζ.compact.exists_bound_of_continuous hζ.smooth.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 : ∀ v : Config n → F, MemLp v 2 volume → ∀ᵐ y,
      (Integrable fun X => ζ X • v (e.join X y)) ∧ ‖e.average ζ v y‖ ^ 2 ≤
        ((∫ X, |ζ X|) * B) * ∫ X, ‖v (e.join X y)‖ ^ 2 := by
    intro v hv
    filter_upwards [(e.integrable_join (hv.integrable_norm_pow two_ne_zero)).1.prod_left_ae,
      (e.aestronglyMeasurable_join hv.aestronglyMeasurable).prodMk_right] with y hy hy'
    have h2 : Integrable fun X => |ζ X| * ‖v (e.join X y)‖ ^ 2 :=
      hy.bdd_mul hi.abs.aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs, abs_abs]
        exact hB X)
    obtain ⟨h3, h4⟩ := sq_norm_integral_smul_le hi hy' h2
    refine ⟨h3, h4.trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun X => abs_nonneg _)
    rw [← integral_const_mul]
    exact integral_mono h2 (hy.const_mul B) fun X =>
      mul_le_mul_of_nonneg_right (hB X) (sq_nonneg _)
  have h2 : ∀ v : Config n → F, MemLp v 2 volume → MemLp (e.average ζ v) 2 volume ∧
      ∫ y, ‖e.average ζ v y‖ ^ 2 ≤ ((∫ X, |ζ X|) * B) * ∫ x, ‖v x‖ ^ 2 := by
    intro v hv
    have h3 : AEStronglyMeasurable (e.average ζ v) volume :=
      ((hi.aestronglyMeasurable.comp_fst.smul
        (e.aestronglyMeasurable_join hv.aestronglyMeasurable)).prod_swap).integral_prod_right'
    obtain ⟨h4, h5⟩ := e.integrable_join (hv.integrable_norm_pow two_ne_zero)
    have h6 : Integrable fun y => ((∫ X, |ζ X|) * B) * ∫ X, ‖v (e.join X y)‖ ^ 2 :=
      h4.integral_prod_right.const_mul _
    have h7 := (h1 v hv).mono fun y hy => hy.2
    have h8 : Integrable fun y => ‖e.average ζ v y‖ ^ 2 :=
      h6.mono' (h3.norm.pow 2) (h7.mono fun y hy => by
        rwa [Real.norm_of_nonneg (sq_nonneg _)])
    refine ⟨(memLp_two_iff_integrable_sq_norm h3).2 h8, (integral_mono_ae h8 h6 h7).trans ?_⟩
    rw [integral_const_mul, h5]
  exact ⟨(h1 u hu).mono fun y hy => hy.1, (h2 u hu).1, _,
    mul_nonneg (integral_nonneg fun X => abs_nonneg _) hB0, fun v hv => (h2 v hv).2⟩

/-- The average paired with a function of the electrons that stay. -/
lemma integral_smul_average (hζ : IsTest ζ) (hu : MemLp u 2 volume) {η : Config q → ℝ}
    (hη : IsTest η) :
    ∫ y, η y • e.average ζ u y = ∫ x, (ζ (e.leaving x) * η (e.staying x)) • u x := by
  rw [← (e.integrable_join ((e.isTest_mul hζ hη).integrable_smul hu)).2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [average, leaving_join, staying_join]
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [smul_smul, mul_comm]

/-- Averages of functions in `H¹`. -/
lemma hasH1Gradient_average (hζ : IsTest ζ) {g : Fin n × Fin 3 → Config n → F}
    (h : HasH1Gradient u g) :
    HasH1Gradient (e.average ζ u) fun p => e.average ζ (g (e (.inr p.1), p.2)) := by
  refine ⟨(e.memLp_average hζ h.memLp).2.1, fun p => (e.memLp_average hζ (h.memLp_gradient _)).2.1,
    fun η hη p => ?_⟩
  rw [e.integral_smul_average hζ h.memLp (hη.partialDeriv p),
    e.integral_smul_average hζ (h.memLp_gradient _) hη, ← h.weak _ (e.isTest_mul hζ hη)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [partialDeriv_mul ((contDiff_leaving hζ.smooth).differentiable (by simp) x)
    ((contDiff_staying hη.smooth).differentiable (by simp) x),
    partialDeriv_leaving_inr e hζ.smooth, partialDeriv_staying_inr e hη.smooth, zero_mul,
    add_zero]

/-- The average of a function in `H²`, with the Laplacian on the test function. -/
lemma hasH2Laplacian_average_sub (hζ : IsTest ζ) {g : Fin n × Fin 3 → Config n → F}
    {l : Config n → F} (h : HasH2Laplacian u g l) :
    HasH2Laplacian (e.average ζ u) (fun p => e.average ζ (g (e (.inr p.1), p.2)))
      fun y => e.average ζ l y - e.average (Δ ζ) u y := by
  have h0 := h.hasH1Gradient.memLp
  have h1 := (e.memLp_average hζ h.memLp_laplacian).2.1
  have h2 := (e.memLp_average hζ.laplacian h0).2.1
  refine ⟨e.hasH1Gradient_average hζ h.hasH1Gradient, h1.sub h2, fun η hη => ?_⟩
  simp only [smul_sub]
  rw [integral_sub (hη.integrable_smul h1) (hη.integrable_smul h2),
    e.integral_smul_average hζ h0 hη.laplacian, e.integral_smul_average hζ h.memLp_laplacian hη,
    e.integral_smul_average hζ.laplacian h0 hη,
    ← h.weak _ (e.isTest_mul hζ hη),
    ← integral_sub ((e.isTest_mul hζ hη).laplacian.integrable_smul h0)
      ((e.isTest_mul hζ.laplacian hη).integrable_smul h0)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [e.laplacian_mul hζ.smooth hη.smooth, ← sub_smul]
  ring_nf

/-- **Averages of functions in `H²`.** -/
theorem hasH2Laplacian_average (hζ : IsTest ζ) {g : Fin n × Fin 3 → Config n → F}
    {l : Config n → F} (h : HasH2Laplacian u g l) :
    HasH2Laplacian (e.average ζ u) (fun p => e.average ζ (g (e (.inr p.1), p.2)))
      fun y => e.average ζ l y +
        ∑ p : Fin m × Fin 3, e.average (partialDeriv p ζ) (g (e (.inl p.1), p.2)) y := by
  have hg := h.hasH1Gradient.memLp_gradient
  have h0 := h.hasH1Gradient.memLp
  have h1 : ∀ p : Fin m × Fin 3,
      MemLp (e.average (partialDeriv p ζ) (g (e (.inl p.1), p.2))) 2 volume :=
    fun p => (e.memLp_average (hζ.partialDeriv p) (hg _)).2.1
  have h2 := (e.memLp_average hζ h.memLp_laplacian).2.1
  refine ⟨e.hasH1Gradient_average hζ h.hasH1Gradient,
    h2.add (memLp_finsetSum _ fun p _ => h1 p), fun η hη => ?_⟩
  · have h3 : ∫ y, η y • ∑ p : Fin m × Fin 3,
        e.average (partialDeriv p ζ) (g (e (.inl p.1), p.2)) y =
        -∫ x, (Δ ζ (e.leaving x) * η (e.staying x)) • u x := by
      simp only [Finset.smul_sum]
      rw [integral_finsetSum _ fun p _ => hη.integrable_smul (h1 p)]
      have h4 : ∀ p : Fin m × Fin 3,
          ∫ y, η y • e.average (partialDeriv p ζ) (g (e (.inl p.1), p.2)) y =
          -∫ x, (partialDeriv p (partialDeriv p ζ) (e.leaving x) * η (e.staying x)) • u x := by
        intro p
        have h5 := (h.hasH1Gradient.weak _ (e.isTest_mul (hζ.partialDeriv p) hη)
          (e (.inl p.1), p.2))
        rw [e.integral_smul_average (hζ.partialDeriv p) (hg _) hη, ← neg_eq_iff_eq_neg, ← h5]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only
        rw [partialDeriv_mul
          ((contDiff_leaving (contDiff_partialDeriv hζ.smooth p)).differentiable (by simp) x)
          ((contDiff_staying hη.smooth).differentiable (by simp) x),
          partialDeriv_leaving_inl e (contDiff_partialDeriv hζ.smooth p),
          partialDeriv_staying_inl e hη.smooth, mul_zero, zero_add]
      simp only [h4]
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun p _ =>
        (e.isTest_mul ((hζ.partialDeriv p).partialDeriv p) hη).integrable_smul h0]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [laplacian_eq_sum_partialDeriv hζ.smooth, Finset.sum_mul, Finset.sum_smul]
    rw [(e.hasH2Laplacian_average_sub hζ h).weak η hη]
    simp only [smul_add, smul_sub]
    rw [integral_add (hη.integrable_smul h2)
      (hη.integrable_smul (memLp_finsetSum _ fun p _ => h1 p)), h3, integral_sub
      (hη.integrable_smul h2) (hη.integrable_smul (e.memLp_average hζ.laplacian h0).2.1),
      e.integral_smul_average hζ.laplacian h0 hη, sub_eq_add_neg]

lemma average_smul_staying (ζ : Config m → ℝ) (b : Config q → ℝ)
    (u : Config n → F) (y : Config q) :
    e.average ζ (fun x => b (e.staying x) • u x) y = b y • e.average ζ u y := by
  simp only [average, staying_join, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [smul_smul, mul_comm]

/-! ### Translates of the weight -/

lemma isTest_translate (hζ : IsTest ζ) (a : Config m) : IsTest fun X => ζ (X - a) :=
  ⟨hζ.smooth.comp (contDiff_id.sub contDiff_const),
    hζ.compact.comp_homeomorph (Homeomorph.subRight a)⟩

lemma partialDeriv_translate (ζ : Config m → ℝ) (a : Config m) (p : Fin m × Fin 3) :
    partialDeriv p (fun X => ζ (X - a)) = fun X => partialDeriv p ζ (X - a) := by
  ext X
  simp only [partialDeriv]
  rw [fderiv_comp_sub]

lemma average_translate (ζ : Config m → ℝ) (u : Config n → F) (a : Config m) (y : Config q) :
    e.average (fun X => ζ (X - a)) u y = translationAverage ζ e.shift u (e.join a y) := by
  simp only [average, translationAverage, ← join_eq_add_shift]
  rw [← integral_add_right_eq_self _ a]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [add_sub_cancel_right, add_comm a]

/-- The integral over the translates of the squares of the norms. -/
lemma integral_average_translate (hζ : IsTest ζ) (hu : MemLp u 2 volume) :
    (Integrable fun a => ∫ y, ‖e.average (fun X => ζ (X - a)) u y‖ ^ 2) ∧
      ∫ a, ∫ y, ‖e.average (fun X => ζ (X - a)) u y‖ ^ 2 =
        ∫ x, ‖translationAverage ζ e.shift u x‖ ^ 2 := by
  have h1 := (memLp_translationAverage (e.shift.continuous.measurable)
    (hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact) hu).1
  obtain ⟨h2, h3⟩ := e.integrable_join (h1.integrable_norm_pow two_ne_zero)
  simp only [average_translate]
  refine ⟨h2.integral_prod_left, ?_⟩
  rw [← integral_prod _ h2, integral_prod_symm _ h2, h3]

lemma integral_average_translate_le (hζ : IsTest ζ) (hu : MemLp u 2 volume) :
    ∫ a, ∫ y, ‖e.average (fun X => ζ (X - a)) u y‖ ^ 2 ≤ (∫ z, |ζ z|) ^ 2 * ∫ x, ‖u x‖ ^ 2 := by
  rw [(e.integral_average_translate hζ hu).2]
  exact (memLp_translationAverage (e.shift.continuous.measurable)
    (hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact) hu).2

/-- The norm of a function by its averages and its derivatives in the electrons that leave. -/
lemma integral_sq_le_average (hζ : IsTest ζ) (h1 : ∫ z, ζ z = 1) {u : Config n → ℂ}
    {g : Fin n × Fin 3 → Config n → ℂ} (h : HasH1Gradient u g) :
    ∫ x, ‖u x‖ ^ 2 ≤ 2 * (∫ a, ∫ y, ‖e.average (fun X => ζ (X - a)) u y‖ ^ 2) +
      2 * (Fintype.card (Fin n × Fin 3) * ∑ p : Fin m × Fin 3,
        (∫ z, |ζ z * e.shift z (e (.inl p.1), p.2)|) ^ 2 * ∫ x, ‖g (e (.inl p.1), p.2) x‖ ^ 2) := by
  have h2 := h.integral_sq_average_sub_le e.shift hζ h1
  have h3 : ∀ (z : Config m) (p : Fin q × Fin 3), e.shift z (e (.inr p.1), p.2) = 0 := by
    intro z p
    simp [shift_apply, join]
  rw [e.sum_coordinates] at h2
  simp only [h3, mul_zero, abs_zero, integral_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, Finset.sum_const_zero, add_zero] at h2
  have hA := (memLp_translationAverage (e.shift.continuous.measurable)
    (hζ.smooth.continuous.integrable_of_hasCompactSupport hζ.compact) h.memLp).1
  have hd := hA.sub h.memLp
  have h4 : ∫ x, ‖u x‖ ^ 2 ≤ 2 * (∫ x, ‖translationAverage ζ e.shift u x‖ ^ 2) +
      2 * ∫ x, ‖translationAverage ζ e.shift u x - u x‖ ^ 2 := by
    have h5 := (hA.integrable_norm_pow two_ne_zero).const_mul 2
    have h6 : Integrable fun x => 2 * ‖translationAverage ζ e.shift u x - u x‖ ^ 2 :=
      (hd.integrable_norm_pow two_ne_zero).const_mul 2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h5 h6]
    refine integral_mono (h.memLp.integrable_norm_pow two_ne_zero) (h5.add h6) fun x => ?_
    have h7 := norm_sub_le (translationAverage ζ e.shift u x)
      (translationAverage ζ e.shift u x - u x)
    rw [sub_sub_cancel] at h7
    change ‖u x‖ ^ 2 ≤ 2 * ‖translationAverage ζ e.shift u x‖ ^ 2 +
      2 * ‖translationAverage ζ e.shift u x - u x‖ ^ 2
    nlinarith [norm_nonneg (u x), sq_nonneg (‖translationAverage ζ e.shift u x‖ -
      ‖translationAverage ζ e.shift u x - u x‖)]
  rw [(e.integral_average_translate hζ h.memLp).2]
  linarith

/-- If the derivatives in the electrons that leave are small, the averages keep the norm. -/
lemma exists_le_integral_average (hζ : IsTest ζ) (h1 : ∫ z, ζ z = 1) : ∃ C, 0 ≤ C ∧
    ∀ (u : Config n → ℂ) (g : Fin n × Fin 3 → Config n → ℂ), HasH1Gradient u g →
      ∫ x, ‖u x‖ ^ 2 ≤ 2 * (∫ a, ∫ y, ‖e.average (fun X => ζ (X - a)) u y‖ ^ 2) +
        C * ∑ p : Fin m × Fin 3, ∫ x, ‖g (e (.inl p.1), p.2) x‖ ^ 2 := by
  refine ⟨2 * (Fintype.card (Fin n × Fin 3) * ∑ p : Fin m × Fin 3,
    (∫ z, |ζ z * e.shift z (e (.inl p.1), p.2)|) ^ 2), by positivity, fun u g h => ?_⟩
  refine (e.integral_sq_le_average hζ h1 h).trans (add_le_add_right ?_ _)
  rw [mul_assoc, mul_assoc, Finset.sum_mul]
  gcongr with p
  exact Finset.single_le_sum (f := fun p : Fin m × Fin 3 => ∫ x, ‖g (e (.inl p.1), p.2) x‖ ^ 2)
    (fun p _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ p)

/-- A zero at the position of an electron that stays is a zero of the average. -/
lemma vanishesWhen_average (hζ : IsTest ζ) {u : Config n → ℂ} (hu : MemLp u 2 volume)
    {j : Fin q} {p : R3} (h : VanishesWhen (e (.inr j)) p u) :
    VanishesWhen j p (e.average ζ u) := by
  obtain ⟨-, -, C, hC, hb⟩ := e.memLp_average hζ hu
  have h1 := h.const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (integral_nonneg fun x => sq_nonneg _) (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hS : MeasurableSet {y : Config q | dist (pos y j) p < r} :=
      (isOpen_lt ((continuous_pos j).dist continuous_const) continuous_const).measurableSet
    have hS' : MeasurableSet {x : Config n | dist (pos x (e (.inr j))) p < r} :=
      (isOpen_lt ((continuous_pos _).dist continuous_const) continuous_const).measurableSet
    have h2 := hb _ (hu.indicator hS'.nullMeasurableSet)
    have h3 : ({x : Config n | dist (pos x (e (.inr j))) p < r}.indicator u) = fun x =>
        ({y : Config q | dist (pos y j) p < r}.indicator (fun _ => (1 : ℝ)) (e.staying x)) •
          u x := by
      ext x
      by_cases hx : dist (pos x (e (.inr j))) p < r
      · rw [Set.indicator_of_mem (by exact hx), Set.indicator_of_mem (by exact hx), one_smul]
      · rw [Set.indicator_of_notMem (by exact hx), Set.indicator_of_notMem (by exact hx),
          zero_smul]
    have h4 : ∀ {α : Type} [MeasurableSpace α] {s : Set α} (f : α → ℂ),
        (fun x => ‖s.indicator f x‖ ^ 2) = s.indicator fun x => ‖f x‖ ^ 2 := by
      intro α _ s f
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [h4, integral_indicator hS', h3] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [average_smul_staying]
    by_cases hy : dist (pos y j) p < r
    · rw [Set.indicator_of_mem (by exact hy), Set.indicator_of_mem (by exact hy), one_smul]
    · rw [Set.indicator_of_notMem (by exact hy), Set.indicator_of_notMem (by exact hy)]
      simp

end Average

end Division

end MolecularGround
