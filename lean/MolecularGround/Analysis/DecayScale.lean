module

public import MolecularGround.Analysis.ExteriorEstimate
public import MolecularGround.Analysis.Recursion
public import MolecularGround.Proofs.KernelEstimate

/-!
# The electrons that stay

The functions in `L²` that decay exponentially are the vectors for the recursion of
`Analysis/Recursion.lean`, with the weights `e^{wN}`, `N = (1 + ∑ⱼ |yⱼ|⁴)^{1/4}` (`decayScale`). The
operator `H_q - L` on them has finitely many localized solutions and an estimate off these
solutions (`exists_kernelScale`).
-/

open MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {q : ℕ}

/-! ## Functions that decay exponentially -/

/-- The norm in `L²` with the weight `e^{wN}`. -/
def expNorm (w : ℝ) (f : Config q → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun y => Real.exp (w * quarticNorm y) • f y) 2 volume

lemma continuous_expWeight (w : ℝ) :
    Continuous fun y : Config q => Real.exp (w * quarticNorm y) :=
  Real.continuous_exp.comp (continuous_const.mul contDiff_quarticNorm.continuous)

lemma expNorm_congr {w : ℝ} {f g : Config q → ℂ} (h : f =ᵐ[volume] g) :
    expNorm w f = expNorm w g :=
  eLpNorm_congr_ae (h.mono fun y hy => by simp only [hy])

lemma expNorm_mono {w w' : ℝ} (h : w ≤ w') {f : Config q → ℂ} (hf : AEStronglyMeasurable f volume) :
    expNorm w f ≤ expNorm w' f := by
  refine eLpNorm_mono ((continuous_expWeight w).aestronglyMeasurable.smul hf) fun y => ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have := (quarticNorm_pos y).le
  gcongr

lemma expNorm_zero (f : Config q → ℂ) : expNorm 0 f = eLpNorm f 2 volume := by
  simp [expNorm]

lemma expNorm_add_le (w : ℝ) (f g : Config q → ℂ) :
    expNorm w (f + g) ≤ expNorm w f + expNorm w g := by
  refine (eLpNorm_congr_ae (ae_of_all _ fun y => ?_)).trans_le (eLpNorm_add_le (by norm_num))
  exact smul_add _ _ _

lemma expNorm_const_smul_le (w : ℝ) (c : ℂ) (f : Config q → ℂ) :
    expNorm w (c • f) ≤ ‖c‖ₑ * expNorm w f := by
  refine (eLpNorm_congr_ae (ae_of_all _ fun y => ?_)).trans_le eLpNorm_const_smul_le
  exact smul_comm (Real.exp _) c (f y)

/-- The functions in `L²` that decay exponentially. -/
def decaying (q : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure (Config q))) where
  carrier := {f | ∃ w > 0, expNorm w f < ⊤}
  zero_mem' := by
    refine ⟨1, one_pos, ?_⟩
    rw [expNorm_congr (Lp.coeFn_zero ..), expNorm]
    simp
  add_mem' := by
    rintro f g ⟨w, hw, h⟩ ⟨w', hw', h'⟩
    refine ⟨min w w', lt_min hw hw', ?_⟩
    rw [expNorm_congr (Lp.coeFn_add f g)]
    exact (expNorm_add_le _ _ _).trans_lt (ENNReal.add_lt_top.2
      ⟨(expNorm_mono (min_le_left _ _) (Lp.memLp f).aestronglyMeasurable).trans_lt h,
        (expNorm_mono (min_le_right _ _) (Lp.memLp g).aestronglyMeasurable).trans_lt h'⟩)
  smul_mem' := by
    rintro c f ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    rw [expNorm_congr (Lp.coeFn_smul c f)]
    exact (expNorm_const_smul_le _ _ _).trans_lt (ENNReal.mul_lt_top eNorm_lt_top h)

/-- A function in `L²` that decays exponentially. -/
abbrev Decaying (q : ℕ) : Type := decaying q

/-- The function that a vector stands for. -/
abbrev Decaying.toFun (z : Decaying q) : Config q → ℂ := (z : Lp ℂ 2 (volume : Measure (Config q)))

lemma Decaying.memLp (z : Decaying q) : MemLp z.toFun 2 volume := Lp.memLp _

/-- A function that decays exponentially, as a vector. -/
def Decaying.mk (f : Config q → ℂ) (h : ∃ w > 0, expNorm w f < ⊤) (hf : MemLp f 2 volume) :
    Decaying q :=
  ⟨hf.toLp f, by
    obtain ⟨w, hw, h⟩ := h
    exact ⟨w, hw, by rwa [expNorm_congr hf.coeFn_toLp]⟩⟩

lemma Decaying.mk_ae {f : Config q → ℂ} (h : ∃ w > 0, expNorm w f < ⊤) (hf : MemLp f 2 volume) :
    (Decaying.mk f h hf).toFun =ᵐ[volume] f := hf.coeFn_toLp

lemma Decaying.ext {z z' : Decaying q} (h : z.toFun =ᵐ[volume] z'.toFun) : z = z' :=
  Subtype.ext (Lp.ext h)

lemma Decaying.add_ae (z z' : Decaying q) : (z + z').toFun =ᵐ[volume] z.toFun + z'.toFun :=
  Lp.coeFn_add _ _

lemma Decaying.sub_ae (z z' : Decaying q) : (z - z').toFun =ᵐ[volume] z.toFun - z'.toFun :=
  Lp.coeFn_sub _ _

lemma Decaying.smul_ae (c : ℂ) (z : Decaying q) : (c • z).toFun =ᵐ[volume] c • z.toFun :=
  Lp.coeFn_smul _ _

lemma Decaying.zero_ae : (0 : Decaying q).toFun =ᵐ[volume] 0 := Lp.coeFn_zero ..

/-- The norms with the weights `e^{wN}`. -/
def decayScale (q : ℕ) : WeightScale (Decaying q) where
  norm w z := expNorm w z.toFun
  add_le w z z' := (expNorm_congr (Decaying.add_ae z z')).trans_le (expNorm_add_le _ _ _)
  smul_le w c z := (expNorm_congr (Decaying.smul_ae c z)).trans_le (expNorm_const_smul_le _ _ _)
  mono z _ _ h := expNorm_mono h z.memLp.aestronglyMeasurable
  finite z := z.2
  definite w _ z h := by
    refine Decaying.ext (Filter.EventuallyEq.trans ?_ Decaying.zero_ae.symm)
    refine ((eLpNorm_eq_zero_iff (by norm_num)).1 h).mono fun y hy => ?_
    exact (smul_eq_zero.1 hy).resolve_left (Real.exp_pos _).ne'

lemma decayScale_norm (w : ℝ) (z : Decaying q) : (decayScale q).norm w z = expNorm w z.toFun := rfl

/-! ## The operator `H_q - L` -/

section Operator

variable {mol : Molecule} {L : ℝ}

/-- The pairs `(z, (H_q - L) z)` of functions that decay exponentially. -/
def shiftedGraph (mol : Molecule) (q : ℕ) (L : ℝ) : Submodule ℂ (Decaying q × Decaying q) where
  carrier := {p | ∃ v dv lv, HasH2Laplacian v dv lv ∧ v =ᵐ[volume] p.1.toFun ∧
    mol.shifted L v lv =ᵐ[volume] p.2.toFun}
  zero_mem' := by
    refine ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, ⟨⟨MemLp.zero', fun _ => MemLp.zero',
      fun η hη i => by simp⟩, MemLp.zero', fun η hη => by simp⟩, Decaying.zero_ae.symm, ?_⟩
    refine Filter.EventuallyEq.trans (ae_of_all _ fun y => ?_) Decaying.zero_ae.symm
    simp [Molecule.shifted]
  add_mem' := by
    rintro p p' ⟨v, dv, lv, h, h1, h2⟩ ⟨v', dv', lv', h', h1', h2'⟩
    refine ⟨_, _, _, h.add h', ?_, ?_⟩
    · filter_upwards [h1, h1', Decaying.add_ae p.1 p'.1] with y h3 h4 h5
      rw [Prod.fst_add, h5, Pi.add_apply, h3, h4]
    · filter_upwards [h2, h2', Decaying.add_ae p.2 p'.2] with y h3 h4 h5
      rw [Prod.snd_add, h5, Pi.add_apply, ← h3, ← h4]
      simp only [Molecule.shifted]
      module
  smul_mem' := by
    rintro c p ⟨v, dv, lv, h, h1, h2⟩
    refine ⟨_, _, _, h.clm (ContinuousLinearMap.mul ℝ ℂ c), ?_, ?_⟩
    · filter_upwards [h1, Decaying.smul_ae c p.1] with y h3 h5
      rw [Prod.smul_fst, h5, Pi.smul_apply, ← h3]
      rfl
    · filter_upwards [h2, Decaying.smul_ae c p.2] with y h3 h5
      rw [Prod.smul_snd, h5, Pi.smul_apply, ← h3]
      simp only [Molecule.shifted, ContinuousLinearMap.mul_apply', smul_eq_mul, Complex.real_smul]
      ring

/-- The localized solutions are orthogonal to the range of `H_q - L`. -/
lemma inner_eq_zero_of_mem_shiftedGraph {b : Lp ℂ 2 (volume : Measure (Config q))}
    (hb : b ∈ localizedSolutions mol q L) {p : Decaying q × Decaying q}
    (hp : p ∈ shiftedGraph mol q L) : inner ℂ b p.2.1 = 0 := by
  have key : ∀ b ∈ localizedSolutions mol q L, (inner ℂ b p.2.1).re = 0 := by
    intro b hb
    obtain ⟨v, dv, lv, h, -, h2⟩ := hp
    obtain ⟨g, hg⟩ := IsLocalizedSolution.exists_isH2Solution hb
    have h3 := integral_inner_shifted (mol := mol) (L := L) h hg
    simp only [shifted_eq_zero, inner_zero_left, integral_zero] at h3
    rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
    refine (integral_congr_ae ?_).trans h3.symm
    filter_upwards [h2] with y hy
    rw [hy, real_inner_eq_re_inner ℂ]
  have h1 := key b hb
  have h2 := key _ (Submodule.smul_mem _ Complex.I hb)
  rw [inner_smul_left] at h2
  exact Complex.ext h1 (by simpa using h2)

/-! ## The estimate off the localized solutions -/

lemma eNorm_le_expNorm {w : ℝ} (hw : 0 ≤ w) (z : Decaying q) : ‖z.1‖ₑ ≤ expNorm w z.toFun := by
  rw [Lp.eNorm_def, ← expNorm_zero]
  exact expNorm_mono hw z.memLp.aestronglyMeasurable

/-- The localized solutions have the weight `e^{b₀N}`. -/
def HasSolutionWeight (mol : Molecule) (q : ℕ) (L b₀ : ℝ) : Prop :=
  ∀ w : Config q → ℂ, IsLocalizedSolution mol L w → expNorm b₀ w < ⊤

/-- The localized solutions span a space of finite dimension. -/
lemma KernelEstimate.finiteDimensional (hK : KernelEstimate) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (h : HasSolutionWeight mol q L b₀) : FiniteDimensional ℂ (localizedSolutions mol q L) := by
  obtain ⟨⟨N, u, hu, hspan⟩, -⟩ := hK mol q L b₀ hb₀ h
  have hu2 : ∀ j, MemLp (u j) 2 volume := fun j => (hu j).memH1.choose_spec.memLp
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun j => (hu2 j).toLp (u j))
  refine Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℂ (Set.range fun j => (hu2 j).toLp (u j))) fun f hf => ?_
  obtain ⟨c, hc⟩ := hspan f hf
  have h1 : f = ∑ j, c j • (hu2 j).toLp (u j) := by
    refine Lp.ext (hc.trans ?_)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => c j • (hu2 j).toLp (u j),
      ae_all_iff.2 fun j => Lp.coeFn_smul (c j) ((hu2 j).toLp (u j)),
      ae_all_iff.2 fun j => (hu2 j).coeFn_toLp] with y h2 h3 h4
    rw [h2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [h3 j, Pi.smul_apply, h4 j, smul_eq_mul]
  rw [h1]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The estimate for vectors that are orthogonal to the localized solutions. -/
lemma KernelEstimate.exists_bound (hK : KernelEstimate) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (h : HasSolutionWeight mol q L b₀) {w : ℝ} (hw : 0 < w) : ∃ w' > 0, w' ≤ w ∧ ∃ C : NNReal,
      ∀ p ∈ shiftedGraph mol q L, expNorm w p.1.toFun < ⊤ →
        (∀ b ∈ localizedSolutions mol q L, inner ℂ b p.1.1 = 0) →
        expNorm w' p.1.toFun ≤ C * expNorm w p.2.toFun := by
  have hd : 0 < min w (b₀ / 2) := lt_min hw (half_pos hb₀)
  obtain ⟨C, hC⟩ := (hK mol q L b₀ hb₀ h).2 (min w (b₀ / 2) / 2) (min w (b₀ / 2)) (by positivity)
    (half_lt_self hd) ((min_le_right _ _).trans_lt (half_lt_self hb₀))
  refine ⟨min w (b₀ / 2) / 2, by positivity, (half_le_self hd.le).trans (min_le_left _ _), C, ?_⟩
  rintro p ⟨v, dv, lv, hv, h1, h2⟩ hp ho
  rw [← expNorm_congr h1, ← expNorm_congr h2] at *
  refine (hC v lv dv hv ?_ fun b hb => ?_).trans ?_
  · exact (expNorm_mono (min_le_left _ _) hv.hasH1Gradient.memLp.aestronglyMeasurable).trans_lt hp
  · have hb2 : MemLp b 2 volume := hb.memH1.choose_spec.memLp
    have h3 := ho (hb2.toLp b) (hb.congr_ae hb2.coeFn_toLp.symm)
    rwa [inner_eq_integral_of_ae hb2.coeFn_toLp h1.symm] at h3
  · gcongr
    exact expNorm_mono (min_le_left _ _) hv.memLp_shifted.aestronglyMeasurable

/-- **The range is closed.** -/
lemma exists_shiftedGraph_limit {w w' : ℝ} (hw : 0 ≤ w) (hw' : 0 < w') {C : NNReal}
    {p : ℕ → Decaying q × Decaying q} {x : Decaying q} (hp : ∀ n, p n ∈ shiftedGraph mol q L)
    (hfin : ∀ n, expNorm w' (p n).1.toFun < ⊤)
    (hC : ∀ n m, expNorm w' ((p n).1 - (p m).1).toFun ≤ C * expNorm w ((p n).2 - (p m).2).toFun)
    (hx : Tendsto (fun n => expNorm w ((p n).2 - x).toFun) atTop (𝓝 0)) :
    ∃ z, (z, x) ∈ shiftedGraph mol q L := by
  have hexp : ∀ y : Config q, Real.exp (-(w' * quarticNorm y)) ≤ 1 := fun y =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hw'.le (quarticNorm_pos y).le))
  -- The functions converge with the weight `e^{w'N}`.
  have hfin' : ∀ n, MemLp (fun y => Real.exp (w' * quarticNorm y) • (p n).1.toFun y) 2 volume :=
    hfin
  have hcauchy : CauchySeq fun n => (hfin' n).toLp := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    have h1 : Tendsto (fun n => C * expNorm w ((p n).2 - x).toFun) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hx (Or.inr ENNReal.coe_ne_top)
    obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))).exists_forall_of_atTop
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [Lp.edist_toLp_toLp]
    refine lt_of_le_of_lt ?_ ((ENNReal.add_lt_add (hN n hn) (hN m hm)).trans_eq
      (ENNReal.add_halves ε))
    rw [← mul_add]
    have h2 : (p n).2 - (p m).2 = ((p n).2 - x) + -((p m).2 - x) := by abel
    refine (le_of_eq ?_).trans ((hC n m).trans (mul_le_mul_right ?_ _))
    · refine eLpNorm_congr_ae ((Decaying.sub_ae (p n).1 (p m).1).mono fun y hy => ?_)
      simp only [Pi.sub_apply] at hy ⊢
      rw [hy, smul_sub]
    · rw [h2]
      exact ((decayScale q).add_le _ _ _).trans (add_le_add_right ((decayScale q).neg_le _ _) _)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hg
  let z : Config q → ℂ := fun y => Real.exp (-(w' * quarticNorm y)) • g y
  have hmeas : AEStronglyMeasurable
      (fun y : Config q => Real.exp (-(w' * quarticNorm y))) volume := by
    simpa only [neg_mul] using (continuous_expWeight (q := q) (-w')).aestronglyMeasurable
  have hle : ∀ (f : Config q → ℂ) y, ‖Real.exp (-(w' * quarticNorm y)) • f y‖ ≤ ‖f y‖ :=
    fun f y => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (hexp y)
  have hz : MemLp z 2 volume :=
    (Lp.memLp g).mono (hmeas.smul (Lp.memLp g).aestronglyMeasurable) (ae_of_all _ (hle g))
  have hz' : expNorm w' z < ⊤ := by
    refine lt_of_eq_of_lt (eLpNorm_congr_ae (ae_of_all _ fun y => ?_)) (Lp.memLp g)
    simp only [z]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have h1 : Tendsto (fun n => eLpNorm ((p n).1.toFun - z) 2 volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le)
      fun n => ?_
    refine eLpNorm_mono_ae ((p n).1.memLp.sub hz).aestronglyMeasurable ?_
    filter_upwards [(hfin' n).coeFn_toLp] with y hy
    rw [Pi.sub_apply, Pi.sub_apply, hy]
    refine (le_of_eq ?_).trans
      (hle (fun y => Real.exp (w' * quarticNorm y) • (p n).1.toFun y - g y) y)
    rw [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  choose v dv lv hv h2 h3 using hp
  have h4 : L2Limit Set.univ v z := ⟨fun n => (hv n).hasH1Gradient.memLp, hz,
    h1.congr fun n => eLpNorm_congr_ae ((h2 n).symm.sub .rfl), by simp, by simp⟩
  have h5 : L2Limit Set.univ (fun n => mol.shifted L (v n) (lv n)) x.toFun := by
    refine ⟨fun n => (hv n).memLp_shifted, x.memLp, ?_, by simp, by simp⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => zero_le)
      fun n => ?_
    refine (eLpNorm_congr_ae (((h3 n).sub .rfl).trans (Decaying.sub_ae _ _).symm)).trans_le ?_
    rw [← expNorm_zero]
    exact expNorm_mono hw (Decaying.memLp _).aestronglyMeasurable
  obtain ⟨G, hG⟩ := exists_shifted_limit hv h4 h5
  refine ⟨.mk z ⟨w', hw', hz'⟩ hz, z, G, _, hG, (Decaying.mk_ae ⟨w', hw', hz'⟩ hz).symm,
    ae_of_all _ fun y => ?_⟩
  simp only [Molecule.shifted]
  module

/-- The component of a function along `b`. -/
def innerWith (b : Lp ℂ 2 (volume : Measure (Config q))) : Decaying q →ₗ[ℂ] ℂ where
  toFun z := inner ℂ b z.1
  map_add' _ _ := inner_add_right _ _ _
  map_smul' _ _ := inner_smul_right _ _ _

lemma innerWith_apply (b : Lp ℂ 2 (volume : Measure (Config q))) (z : Decaying q) :
    innerWith b z = inner ℂ b z.1 := rfl

lemma isScaleMap_innerWith (b : Lp ℂ 2 (volume : Measure (Config q))) :
    IsScaleMap (decayScale q) .scalar (innerWith b) := by
  refine fun w hw => ⟨1, one_pos, ‖b‖₊, fun z => ?_⟩
  refine le_trans ?_ (mul_le_mul_right (eNorm_le_expNorm hw.le z) _)
  change ‖inner ℂ b z.1‖ₑ ≤ _
  exact ENNReal.coe_le_coe.2 (nnNorm_inner_le_nnNorm (𝕜 := ℂ) b z.1)

/-- **The operator `H_q - L` for the recursion.** The components are the inner products with an
orthonormal basis of the localized solutions. -/
theorem KernelEstimate.exists_kernelScale (hK : KernelEstimate) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (h : HasSolutionWeight mol q L b₀) : ∃ T : KernelScale (decayScale q),
      T.graph = shiftedGraph mol q L ∧ ∃ b : Fin T.size → Lp ℂ 2 (volume : Measure (Config q)),
        (∀ j, b j ∈ localizedSolutions mol q L) ∧ ∀ j, T.comp j = innerWith (b j) := by
  obtain ⟨n, b, hb, hbL, hspan⟩ : ∃ (n : ℕ) (b : Fin n → Lp ℂ 2 (volume : Measure (Config q))),
      Orthonormal ℂ b ∧ (∀ j, b j ∈ localizedSolutions mol q L) ∧
        localizedSolutions mol q L ≤ Submodule.span ℂ (Set.range b) := by
    have := hK.finiteDimensional hb₀ h
    let b := stdOrthonormalBasis ℂ (localizedSolutions mol q L)
    refine ⟨_, fun j => (b j).1,
      b.orthonormal.comp_linearIsometry (localizedSolutions mol q L).subtypeₗᵢ,
      fun j => (b j).2, fun f hf => ?_⟩
    have h1 := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    rw [Submodule.coe_sum] at h1
    change _ = f at h1
    rw [← h1]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : ∀ p : Decaying q, (∀ j, innerWith (b j) p = 0) →
      ∀ f ∈ localizedSolutions mol q L, inner ℂ f p.1 = 0 := by
    intro p hp f hf
    replace hf := hspan hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j, rfl⟩ := hf
      exact hp j
    | zero => exact inner_zero_left _
    | add f g _ _ hf hg => rw [inner_add_left, hf, hg, add_zero]
    | smul c f _ hf => rw [inner_smul_left, hf, mul_zero]
  refine ⟨{
    graph := shiftedGraph mol q L
    size := n
    sol := fun j => ⟨b j, b₀, hb₀, h _ (hbL j)⟩
    comp := fun j => innerWith (b j)
    weight := b₀
    weight_pos := hb₀
    sol_weight := fun j => h _ (hbL j)
    isScaleMap_comp := fun j => isScaleMap_innerWith (b j)
    comp_sol := fun i j => orthonormal_iff_ite.1 hb i j
    sol_mem := fun j => ?_
    comp_eq_zero := fun p hp j => inner_eq_zero_of_mem_shiftedGraph (hbL j) hp
    estimate := fun w hw => ?_
    closed := fun w hw p x hp hx => ?_ }, rfl, b, hbL, fun _ => rfl⟩
  · obtain ⟨g, hg⟩ := IsLocalizedSolution.exists_isH2Solution (hbL j)
    refine ⟨_, g, _, hg, .rfl, ?_⟩
    exact Filter.EventuallyEq.trans (ae_of_all _ fun y => shifted_eq_zero y) Decaying.zero_ae.symm
  · obtain ⟨w', hw', -, C, hC⟩ := hK.exists_bound hb₀ h hw
    exact ⟨w', hw', C, fun p hp h1 h2 => hC p hp h1 (horth _ h2)⟩
  · obtain ⟨w', hw', hle, C, hC⟩ := hK.exists_bound hb₀ h hw
    refine exists_shiftedGraph_limit hw.le hw' (fun n => (hp n).1)
      (fun n => ((decayScale q).mono _ hle).trans_lt (hp n).2.1) (C := C) (fun n m => ?_) hx
    refine hC _ (Submodule.sub_mem _ (hp n).1 (hp m).1) ?_ (horth _ fun j => ?_)
    · rw [Prod.fst_sub, sub_eq_add_neg]
      exact ((decayScale q).add_le _ _ _).trans_lt (ENNReal.add_lt_top.2
        ⟨(hp n).2.1, ((decayScale q).neg_le _ _).trans_lt (hp m).2.1⟩)
    · rw [Prod.fst_sub, map_sub, (hp n).2.2 j, (hp m).2.2 j, sub_zero]

end Operator

end MolecularGround
