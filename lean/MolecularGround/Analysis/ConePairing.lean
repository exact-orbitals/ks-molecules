module

public import MolecularGround.Analysis.ConeFamily

/-!
# Pairings with dilated test functions

For `f(y)` in `L²` and a function `g` in `L²` for bounded `X`, `Division.pairing e h f g l b`
is the integral of `(D_l b)(X) conj f(y) g(X, y)`, where `D_l b` is the dilated test function. It is
bounded by the supremum of `b` and the norm of `g` in `L²` over the support of `D_l b`
(`Division.exists_norm_pairing_le`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ} {𝒞 : Set (Config m)}

/-- **The inequality of Cauchy and Schwarz.** -/
lemma eNorm_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {F g : α → ℂ}
    (hF : AEStronglyMeasurable F μ) (hg : AEStronglyMeasurable g μ) :
    ‖∫ x, F x * g x ∂μ‖ₑ ≤ eLpNorm F 2 μ * eLpNorm g 2 μ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm (f := fun x => F x * g x) (hF.mul hg)]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hF hg

namespace Division

lemma measurableEmbedding_join (e : Division n m q) :
    MeasurableEmbedding fun p : Config m × Config q => e.join p.1 p.2 :=
  e.joinL.toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (Config m × Config q)).measurableEmbedding

/-- The norm of a product `ζ(X) f(y)` in `L²`. -/
lemma eLpNorm_tensor (e : Division n m q) {ζ : Config m → ℝ} {f : Config q → ℂ}
    (hζ : AEStronglyMeasurable ζ volume) (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun x : Config n => ζ (e.leaving x) • f (e.staying x)) volume ∧
      eLpNorm (fun x : Config n => ζ (e.leaving x) • f (e.staying x)) 2 volume =
        eLpNorm ζ 2 volume * eLpNorm f 2 volume := by
  have hT := e.measurePreserving_join
  have m1 :
      AEStronglyMeasurable (fun x : Config n => ζ (e.leaving x) • f (e.staying x)) volume := by
    have h1 : AEStronglyMeasurable (fun z : Config m × Config q => ζ z.1 • f z.2)
        (volume.prod volume) := hζ.comp_fst.smul hf.comp_snd
    refine (hT.aestronglyMeasurable_comp_iff e.measurableEmbedding_join).1 ?_
    refine h1.congr (ae_of_all _ fun z => ?_)
    simp only [Function.comp_apply, leaving_join, staying_join]
  refine ⟨m1, ?_⟩
  have h2 : eLpNorm (fun x : Config n => ζ (e.leaving x) • f (e.staying x)) 2 volume ^ 2 =
      (eLpNorm ζ 2 volume * eLpNorm f 2 volume) ^ 2 := by
    rw [eLpNorm_two_sq m1, mul_pow, eLpNorm_two_sq hζ, eLpNorm_two_sq hf,
      ← lintegral_prod_mul (hζ.eNorm.pow_const 2) (hf.eNorm.pow_const 2),
      ← hT.lintegral_comp_emb e.measurableEmbedding_join]
    refine lintegral_congr fun z => ?_
    simp only [leaving_join, staying_join, eNorm_smul, mul_pow]
  exact le_antisymm (ennreal_le_of_sq_le h2.le) (ennreal_le_of_sq_le h2.ge)

variable (e : Division n m q) (h : IsOpenCone 𝒞) (f : Config q → ℂ) (g : Config n → ℂ)

/-- The integral of `(D_l b)(X) conj f(y) g(X, y)`. -/
def pairing (l : ℝ) (b : OpenTest 𝒞) : ℂ :=
  ∫ x, OpenTest.dilate h l b (e.leaving x) • (conj (f (e.staying x)) * g x)

/-- The function is in `L²` for bounded `X`. -/
def IsLocal (g : Config n → ℂ) : Prop :=
  ∀ R : ℝ, MemLp g 2 (volume.restrict {x | ‖e.leaving x‖ ≤ R})

variable {e h f g}

lemma measurableSet_leaving_le (e : Division n m q) (R : ℝ) :
    MeasurableSet {x : Config n | ‖e.leaving x‖ ≤ R} :=
  (isClosed_le e.continuous_leaving.norm continuous_const).measurableSet

lemma IsLocal.aestronglyMeasurable (hg : e.IsLocal g) : AEStronglyMeasurable g volume := by
  have h1 : ⋃ k : ℕ, {x : Config n | ‖e.leaving x‖ ≤ k} = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge ‖e.leaving x‖
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  have h2 : AEStronglyMeasurable g (volume.restrict (⋃ k : ℕ, {x | ‖e.leaving x‖ ≤ k})) :=
    AEStronglyMeasurable.iUnion fun k => (hg k).aestronglyMeasurable
  rwa [h1, Measure.restrict_univ] at h2

/-- The product with a function of `X` in `L²` with bounded support is integrable. -/
lemma IsLocal.integrable (hf : MemLp f 2 volume) (hg : e.IsLocal g) {ζ : Config m → ℝ}
    (hζ : MemLp ζ 2 volume) {R : ℝ} (hR : ∀ X, R < ‖X‖ → ζ X = 0) :
    Integrable fun x => ζ (e.leaving x) • (conj (f (e.staying x)) * g x) := by
  have hf' : AEStronglyMeasurable (fun y => conj (f y)) volume := hf.star.aestronglyMeasurable
  obtain ⟨m1, h1⟩ := e.eLpNorm_tensor hζ.aestronglyMeasurable hf'
  have h2 : MemLp (fun x : Config n => ζ (e.leaving x) • conj (f (e.staying x))) 2 volume := by
    rw [memLp_iff, h1]
    exact ENNReal.mul_lt_top hζ.eLpNorm_lt_top hf.star.eLpNorm_lt_top
  have h3 : IntegrableOn (fun x : Config n => (ζ (e.leaving x) • conj (f (e.staying x))) * g x)
      {x | ‖e.leaving x‖ ≤ R} volume := (h2.restrict _).integrable_mul (hg R)
  refine (h3.integrable_of_forall_notMem_eq_zero fun x hx => ?_).congr
    (ae_of_all _ fun x => smul_mul_assoc _ _ _)
  rw [hR _ (not_le.1 hx), zero_smul, zero_mul]

lemma IsLocal.integrable_dilate (hf : MemLp f 2 volume) (hg : e.IsLocal g) (l : ℝ)
    (b : OpenTest 𝒞) :
    Integrable fun x => OpenTest.dilate h l b (e.leaving x) • (conj (f (e.staying x)) * g x) := by
  have h1 := (OpenTest.dilate h l b).isTest
  obtain ⟨R, hR⟩ := h1.compact.isCompact.isBounded.subset_closedBall 0
  refine hg.integrable hf h1.memLp (R := R)
    fun X hX => ?_
  by_contra h5
  exact hX.not_ge (by simpa using hR (subset_tsupport _ h5))

lemma isLocal_smul {u : Config n → ℂ} (hu : MemLp u 2 volume) {φ : Config n → ℝ}
    (hφ : Measurable φ) (hB : ∀ R, ∃ B, ∀ x, ‖e.leaving x‖ ≤ R → |φ x| ≤ B) :
    e.IsLocal fun x => φ x • u x := fun R => by
  obtain ⟨B, hB⟩ := hB R
  refine lt_of_le_of_lt (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := B)
    (hφ.aestronglyMeasurable.smul hu.aestronglyMeasurable).restrict ?_ 2)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.restrict _))
  filter_upwards [ae_restrict_mem (e.measurableSet_leaving_le R)] with x hx
  rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)

lemma pairing_add {g' : Config n → ℂ} (hf : MemLp f 2 volume) (hg : e.IsLocal g)
    (hg' : e.IsLocal g') (l : ℝ) (b : OpenTest 𝒞) :
    e.pairing h f (fun x => g x + g' x) l b = e.pairing h f g l b + e.pairing h f g' l b := by
  rw [pairing, pairing, pairing,
    ← integral_add (hg.integrable_dilate hf l b) (hg'.integrable_dilate hf l b)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [mul_add, smul_add])

/-- The pairing as a linear map. -/
def pairingL (e : Division n m q) (h : IsOpenCone 𝒞) (hf : MemLp f 2 volume) (hg : e.IsLocal g)
    (l : ℝ) : OpenTest 𝒞 →ₗ[ℝ] ℂ where
  toFun := e.pairing h f g l
  map_add' a b := by
    simp only [pairing, map_add, OpenTest.add_apply, add_smul]
    exact integral_add (hg.integrable_dilate hf l a) (hg.integrable_dilate hf l b)
  map_smul' c a := by
    simp only [pairing, map_smul, OpenTest.smul_apply, RingHom.id_apply, ← integral_smul, smul_smul]

@[simp] lemma pairingL_apply (hf : MemLp f 2 volume) (hg : e.IsLocal g) (l : ℝ) (b : OpenTest 𝒞) :
    e.pairingL h hf hg l b = e.pairing h f g l b := rfl

variable (e h) in
/-- **The bound for pairings.** -/
lemma exists_norm_pairing_le (hf : MemLp f 2 volume) {K : Set (Config m)} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ (g : Config n → ℂ), e.IsLocal g → ∀ l ≥ 0, ∀ (b : OpenTest 𝒞) (M G : ℝ),
      (∀ x ∉ K, b x = 0) → (∀ x, |b x| ≤ M) → 0 ≤ G →
        eLpNorm g 2 (volume.restrict {x | Real.exp (-l) • e.leaving x ∈ K}) ≤ ENNReal.ofReal G →
          ‖e.pairing h f g l b‖ ≤ C * M * G := by
  set c := volume K ^ (1 / 2 : ℝ) * eLpNorm f 2 volume with hc
  have hc' : c ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne) hf.eLpNorm_ne_top
  refine ⟨c.toReal, ENNReal.toReal_nonneg, fun g hg l hl b M G hb hM hG hgG => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set T := {x : Config n | Real.exp (-l) • e.leaving x ∈ K} with hT
  have hTm : MeasurableSet T :=
    (hK.isClosed.preimage (e.continuous_leaving.const_smul (Real.exp (-l)))).measurableSet
  have h1 : e.pairing h f g l b = ∫ x in T, (OpenTest.dilate h l b (e.leaving x) •
      conj (f (e.staying x))) * g x := by
    rw [pairing, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T)]
    · exact integral_congr_ae (ae_of_all _ fun x => (smul_mul_assoc _ _ _).symm)
    · intro x hx
      rw [OpenTest.dilate_apply, hb _ hx, mul_zero, zero_smul]
  obtain ⟨m1, h2⟩ := e.eLpNorm_tensor (OpenTest.smooth (OpenTest.dilate h l b)
    ).continuous.aestronglyMeasurable (f := fun y => conj (f y)) hf.star.aestronglyMeasurable
  have h3 : eLpNorm (fun y => conj (f y)) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_conj f 2 volume
  have h4 : ‖e.pairing h f g l b‖ₑ ≤ ENNReal.ofReal (c.toReal * M * G) := by
    rw [h1]
    refine (eNorm_integral_mul_le m1.restrict hg.aestronglyMeasurable.restrict).trans ?_
    refine (mul_le_mul'
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h2.le) hgG).trans ?_
    rw [h3]
    refine (mul_le_mul' (mul_le_mul' (eLpNorm_dilate_le h hK b hb hM hl) le_rfl) le_rfl).trans
      (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hc', hc]
    ring
  rw [← ofReal_norm] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4

end Division

end MolecularGround
