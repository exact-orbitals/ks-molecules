module

public import MolecularGround.Analysis.AverageBounds
public import MolecularGround.Analysis.TagExponent

/-!
# Averages of a solution over a cone, and their equation

For a test function `b` of the positions of the electrons that leave and a function `v` of all
positions, `Division.avg v b` is the average `∫ b(X) v(X, y) dX`, as a function of `y` that decays
exponentially. This is defined for the functions `v` with `Division.IsAveraged`.

* `Division.avg_equation`: the averages of a solution solve an equation for the electrons that stay.
* `Division.avg_split`: a factor `∑ f(X) g(y)` of `v`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {n m q : ℕ}

/-! ## Functions that decay exponentially -/

namespace Decaying

lemma memLp_of_expNorm {f : Config q → ℂ} (h : ∃ w > 0, expNorm w f < ⊤) : MemLp f 2 volume := by
  obtain ⟨w, hw, h⟩ := h
  have h0 : MemLp (fun y => Real.exp (w * quarticNorm y) • f y) 2 volume := h
  have h1 : AEStronglyMeasurable f volume := by
    refine ((continuous_expWeight (q := q) (-w)).aestronglyMeasurable.smul
      h0.aestronglyMeasurable).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.smul_apply', smul_smul, ← Real.exp_add]
    rw [← add_mul, neg_add_cancel, zero_mul, Real.exp_zero, one_smul]
  exact ((expNorm_zero f).symm.trans_le (expNorm_mono hw.le h1)).trans_lt h

open Classical in
/-- A function of `y` as a vector. It is zero if the function does not decay exponentially. -/
def of (f : Config q → ℂ) : Decaying q :=
  if h : ∃ w > 0, expNorm w f < ⊤ then mk f h (memLp_of_expNorm h) else 0

variable {f g : Config q → ℂ}

lemma of_ae (h : ∃ w > 0, expNorm w f < ⊤) : (of f).toFun =ᵐ[volume] f := by
  rw [of, dite_eq_left h]
  exact mk_ae h _

lemma of_eq (h : ∃ w > 0, expNorm w f < ⊤) {z : Decaying q} (hz : z.toFun =ᵐ[volume] f) :
    of f = z := ext (Filter.EventuallyEq.trans (of_ae h) hz.symm)

lemma norm_of_le (w : ℝ) (f : Config q → ℂ) : (decayScale q).norm w (of f) ≤ expNorm w f := by
  by_cases h : ∃ w > 0, expNorm w f < ⊤
  · exact (expNorm_congr (of_ae h)).le
  · rw [of, dite_eq_right h, WeightScale.norm_zero]
    exact zero_le

/-! ### The product with a function of `y` -/

/-- `g` is continuous and grows at most like a power of `|y|`. -/
def IsPolynomial (g : Config q → ℂ) : Prop :=
  Continuous g ∧ ∃ (C : ℝ) (p : ℕ), ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ p

lemma exists_expNorm_mul_le (hg : IsPolynomial g) {w w' : ℝ} (hw : w' < w) :
    ∃ C : NNReal, ∀ f : Config q → ℂ, AEStronglyMeasurable f volume →
      expNorm w' (fun y => g y * f y) ≤ C * expNorm w f := by
  obtain ⟨hgc, C, p, h⟩ := hg
  obtain ⟨C', hC', h1⟩ := exists_pow_le_exp p (κ := (w - w') / (q + 2))
    (div_pos (by linarith) (by positivity))
  have hC : 0 ≤ C := by
    have h2 := (norm_nonneg _).trans (h 0)
    simpa using h2
  refine ⟨Real.toNNReal (C * C'), fun f hf => ?_⟩
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((continuous_expWeight w').aestronglyMeasurable.smul
    (hgc.aestronglyMeasurable.mul hf)) (ae_of_all _ fun y => ?_) 2
  have h2 := h1 (1 + ‖y‖) (by positivity)
  have h3 := norm_le_quarticNorm y
  have h4 := one_le_quarticNorm y
  have h5 : (w - w') / (q + 2) * (1 + ‖y‖) ≤ (w - w') * quarticNorm y := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h6 : ‖g y‖ ≤ C * (C' * Real.exp ((w - w') * quarticNorm y)) :=
    (h y).trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 h5) hC')) hC)
  change ‖Real.exp (w' * quarticNorm y) • (g y * f y)‖ ≤ _
  rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (w' * quarticNorm y) * (‖g y‖ * ‖f y‖)
      ≤ Real.exp (w' * quarticNorm y) *
        (C * (C' * Real.exp ((w - w') * quarticNorm y)) * ‖f y‖) := by gcongr
    _ = C * C' * (Real.exp (w' * quarticNorm y + (w - w') * quarticNorm y) * ‖f y‖) := by
        rw [Real.exp_add]; ring
    _ = _ := by rw [← add_mul, add_sub_cancel]

lemma exists_expNorm_mul_lt (hg : IsPolynomial g) (z : Decaying q) :
    ∃ w > 0, expNorm w (fun y => g y * z.toFun y) < ⊤ := by
  obtain ⟨w, hw, h⟩ := z.2
  obtain ⟨C, hC⟩ := exists_expNorm_mul_le hg (half_lt_self hw)
  exact ⟨w / 2, half_pos hw, (hC _ z.memLp.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top h)⟩

/-- The product with a function `g` that grows at most like a power of `|y|`. -/
def mulBy (hg : IsPolynomial g) : Decaying q →ₗ[ℂ] Decaying q where
  toFun z := of fun y => g y * z.toFun y
  map_add' z z' := by
    refine of_eq (exists_expNorm_mul_lt hg _) ?_
    filter_upwards [add_ae z z',
      add_ae (of fun y => g y * z.toFun y) (of fun y => g y * z'.toFun y),
      of_ae (exists_expNorm_mul_lt hg z), of_ae (exists_expNorm_mul_lt hg z')] with y h1 h2 h3 h4
    rw [h2, h1, Pi.add_apply, Pi.add_apply, h3, h4, mul_add]
  map_smul' c z := by
    refine of_eq (exists_expNorm_mul_lt hg _) ?_
    filter_upwards [smul_ae c z, smul_ae c (of fun y => g y * z.toFun y),
      of_ae (exists_expNorm_mul_lt hg z)] with y h1 h2 h3
    rw [RingHom.id_apply, h2, h1, Pi.smul_apply, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

lemma mulBy_ae (hg : IsPolynomial g) (z : Decaying q) :
    (mulBy hg z).toFun =ᵐ[volume] fun y => g y * z.toFun y := of_ae (exists_expNorm_mul_lt hg z)

lemma isScaleMap_mulBy (hg : IsPolynomial g) :
    IsScaleMap (decayScale q) (decayScale q) (mulBy hg) := by
  intro w hw
  obtain ⟨C, hC⟩ := exists_expNorm_mul_le hg (half_lt_self hw)
  exact ⟨w / 2, half_pos hw, C, fun z => (norm_of_le _ _).trans (hC _ z.memLp.aestronglyMeasurable)⟩

lemma sum_ae {κ : Type*} (s : Finset κ) (z : κ → Decaying q) :
    (∑ j ∈ s, z j).toFun =ᵐ[volume] fun y => ∑ j ∈ s, (z j).toFun y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero_ae
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [add_ae (z j) (∑ j ∈ s, z j), ih] with y h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert hj]

end Decaying

/-! ## Averages as vectors -/

namespace Division

variable {𝒞 : Set (Config m)} {e : Division n m q}

/-- The averages of `v` over the cone `𝒞` exist and decay exponentially. -/
structure IsAveraged (e : Division n m q) (𝒞 : Set (Config m)) (v : Config n → ℂ) : Prop where
  integrable : ∀ b : OpenTest 𝒞, ∀ᵐ y, Integrable fun X => b X • v (e.join X y)
  decay : ∀ b : OpenTest 𝒞, ∃ w > 0, expNorm w (e.average b v) < ⊤

/-- The average `∫ b(X) v(X, y) dX` as a vector. -/
def avg (e : Division n m q) (v : Config n → ℂ) (b : OpenTest 𝒞) : Decaying q :=
  .of (e.average b v)

variable {u v v' : Config n → ℂ}

lemma IsAveraged.avg_ae (h : IsAveraged e 𝒞 v) (b : OpenTest 𝒞) :
    (e.avg v b).toFun =ᵐ[volume] e.average b v := Decaying.of_ae (h.decay b)

/-- A vector that agrees with the average. -/
lemma avg_eq {b : OpenTest 𝒞} {z : Decaying q} (h : e.average b v =ᵐ[volume] z.toFun) :
    (∃ w > 0, expNorm w (e.average b v) < ⊤) ∧ e.avg v b = z := by
  have h1 : ∃ w > 0, expNorm w (e.average b v) < ⊤ := by
    obtain ⟨w, hw, h1⟩ := z.2
    exact ⟨w, hw, by rwa [expNorm_congr h]⟩
  exact ⟨h1, Decaying.of_eq h1 h.symm⟩

lemma IsAveraged.avg_add (h : IsAveraged e 𝒞 v) (b b' : OpenTest 𝒞) :
    e.avg v (b + b') = e.avg v b + e.avg v b' := by
  refine (avg_eq ?_).2
  filter_upwards [h.integrable b, h.integrable b', h.avg_ae b, h.avg_ae b',
    Decaying.add_ae (e.avg v b) (e.avg v b')] with y h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h3, h4, average, average, average, ← integral_add h1 h2]
  exact integral_congr_ae (ae_of_all _ fun X => add_smul _ _ _)

lemma IsAveraged.avg_smul (h : IsAveraged e 𝒞 v) (c : ℝ) (b : OpenTest 𝒞) :
    e.avg v (c • b) = (c : ℂ) • e.avg v b := by
  refine (avg_eq ?_).2
  filter_upwards [h.avg_ae b, Decaying.smul_ae (c : ℂ) (e.avg v b)] with y h3 h5
  rw [h5, Pi.smul_apply, h3, average, average, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [OpenTest.smul_apply, mul_smul, Complex.coe_smul]

lemma IsAveraged.add (h : IsAveraged e 𝒞 v) (h' : IsAveraged e 𝒞 v') :
    IsAveraged e 𝒞 (fun x => v x + v' x) ∧
      ∀ b : OpenTest 𝒞, e.avg (fun x => v x + v' x) b = e.avg v b + e.avg v' b := by
  have h0 : ∀ b : OpenTest 𝒞, e.average b (fun x => v x + v' x) =ᵐ[volume]
      (e.avg v b + e.avg v' b).toFun := fun b => by
    filter_upwards [h.integrable b, h'.integrable b, h.avg_ae b, h'.avg_ae b,
      Decaying.add_ae (e.avg v b) (e.avg v' b)] with y h1 h2 h3 h4 h5
    rw [h5, Pi.add_apply, h3, h4, average, average, average, ← integral_add h1 h2]
    exact integral_congr_ae (ae_of_all _ fun X => smul_add _ _ _)
  refine ⟨⟨fun b => ?_, fun b => (avg_eq (h0 b)).1⟩, fun b => (avg_eq (h0 b)).2⟩
  filter_upwards [h.integrable b, h'.integrable b] with y h1 h2
  exact (h1.add h2).congr (ae_of_all _ fun X => (smul_add _ _ _).symm)

/-- A factor that is a finite sum of products `f(X) g(y)`. -/
lemma IsAveraged.split (h : IsAveraged e 𝒞 v) (h𝒞 : IsOpen 𝒞) {ν : Type*} [Fintype ν]
    {f : ν → Config m → ℝ} {g : ν → Config q → ℂ} {s : Config m → Config q → ℂ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) 𝒞) (hg : ∀ j, Decaying.IsPolynomial (g j))
    (hs : ∀ X ∈ 𝒞, ∀ y, s X y = ∑ j, f j X • g j y) :
    IsAveraged e 𝒞 (fun x => s (e.leaving x) (e.staying x) * v x) ∧
      ∀ b : OpenTest 𝒞, e.avg (fun x => s (e.leaving x) (e.staying x) * v x) b =
        ∑ j, Decaying.mulBy (hg j) (e.avg v (OpenTest.mul h𝒞 (hf j) b)) := by
  have h0 : ∀ (b : OpenTest 𝒞) (X : Config m) (y : Config q),
      b X • (s X y * v (e.join X y)) =
        ∑ j, g j y * ((OpenTest.mul h𝒞 (hf j) b) X • v (e.join X y)) := fun b X y => by
    by_cases hX : X ∈ 𝒞
    · rw [hs X hX, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [OpenTest.mul_apply, Complex.real_smul]
      push_cast
      ring
    · have h1 : b X = 0 := b.eq_zero X fun h => hX (b.2.2 h)
      simp [h1]
  have h2 : ∀ b : OpenTest 𝒞, ∀ᵐ y, ∀ j, Integrable fun X =>
      g j y * ((OpenTest.mul h𝒞 (hf j) b) X • v (e.join X y)) := fun b =>
    ae_all_iff.2 fun j => (h.integrable (OpenTest.mul h𝒞 (hf j) b)).mono fun y hy =>
      hy.const_mul _
  have h3 : ∀ b : OpenTest 𝒞, e.average b (fun x => s (e.leaving x) (e.staying x) * v x)
      =ᵐ[volume] (∑ j, Decaying.mulBy (hg j) (e.avg v (OpenTest.mul h𝒞 (hf j) b))).toFun := by
    intro b
    filter_upwards [h2 b, Decaying.sum_ae Finset.univ fun j =>
      Decaying.mulBy (hg j) (e.avg v (OpenTest.mul h𝒞 (hf j) b)),
      ae_all_iff.2 fun j => Decaying.mulBy_ae (hg j) (e.avg v (OpenTest.mul h𝒞 (hf j) b)),
      ae_all_iff.2 fun j => h.avg_ae (OpenTest.mul h𝒞 (hf j) b)] with y h4 h5 h6 h7
    rw [h5, average]
    simp only [leaving_join, staying_join, h0, h6, h7]
    rw [integral_finsetSum _ fun j _ => h4 j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  refine ⟨⟨fun b => ?_, fun b => (avg_eq (h3 b)).1⟩, fun b => (avg_eq (h3 b)).2⟩
  filter_upwards [h2 b] with y hy
  simp only [leaving_join, staying_join, h0]
  exact integrable_finsetSum _ fun j _ => hy j

/-! ## The equation of the averages -/

section Equation

variable {mol : Molecule} {D L : ℝ} {ζ : Config m → ℝ} {η : Config q → ℝ} {f : Config n → ℂ}

/-- The average paired with a function `η` of the electrons that stay. -/
lemma integral_smul_average_of_integrable (e : Division n m q)
    (h : Integrable fun x => (ζ (e.leaving x) * η (e.staying x)) • v x) :
    (Integrable fun y => η y • e.average ζ v y) ∧
      ∫ y, η y • e.average ζ v y = ∫ x, (ζ (e.leaving x) * η (e.staying x)) • v x := by
  obtain ⟨h3, h4⟩ := e.integrable_join h
  have h5 : ∀ y, ∫ X, (ζ (e.leaving (e.join X y)) * η (e.staying (e.join X y))) •
      v (e.join X y) = η y • e.average ζ v y := fun y => by
    rw [average, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [leaving_join, staying_join, smul_smul, mul_comm]
  simp only [h5] at h4
  refine ⟨?_, h4⟩
  simpa only [h5] using h3.integral_prod_right

lemma hamiltonian_mul (mol : Molecule) (e : Division n m q) (hζ : ContDiff ℝ ∞ ζ)
    (hη : ContDiff ℝ ∞ η) (x : Config n) :
    mol.hamiltonian (fun x => ζ (e.leaving x) * η (e.staying x)) x =
      ζ (e.leaving x) * mol.hamiltonian η (e.staying x) +
        (mol.tagEnergy (e.leaving x) (e.staying x) * ζ (e.leaving x) -
          1 / 2 * Δ ζ (e.leaving x)) * η (e.staying x) := by
  have h1 := coulombEnergy_join mol e (e.leaving x) (e.staying x)
  rw [e.join_leaving_staying] at h1
  simp only [Molecule.hamiltonian, e.laplacian_mul hζ hη, h1]
  ring

lemma memLp_coulombEnergy_staying (mol : Molecule) (e : Division n m q)
    {du : Fin n × Fin 3 → Config n → ℂ} (h : HasH1Gradient u du) :
    MemLp (fun x => mol.coulombEnergy (e.staying x) • u x) 2 volume :=
  h.memLp_coulombEnergy_select (mol := mol) (e := fun j => e (.inr j))
    (e.injective.comp Sum.inr_injective)

lemma memLp_tagEnergy (mol : Molecule) (e : Division n m q)
    {du : Fin n × Fin 3 → Config n → ℂ} (h : HasH1Gradient u du) :
    MemLp (fun x => mol.tagEnergy (e.leaving x) (e.staying x) • u x) 2 volume := by
  refine ((h.memLp_coulombEnergy_smul (mol := mol)).sub
    (memLp_coulombEnergy_staying mol e h)).ae_eq (ae_of_all _ fun x => ?_)
  have h1 := coulombEnergy_join mol e (e.leaving x) (e.staying x)
  rw [e.join_leaving_staying] at h1
  simp only [Pi.sub_apply, h1]
  module

/-- **The equation of the averages.** -/
theorem mem_shiftedGraph_avg (h : SolvesWithSource mol (L - 1 / 2 * D ^ 2) u f)
    (hu : IsAveraged e 𝒞 u)
    (hT : IsAveraged e 𝒞 fun x => mol.tagEnergy (e.leaving x) (e.staying x) • u x)
    (hf : IsAveraged e 𝒞 f) {b b' : OpenTest 𝒞}
    (hb : ∀ X, b' X = 1 / 2 * Δ (b : Config m → ℝ) X - 1 / 2 * D ^ 2 * b X) :
    (e.avg u b, e.avg u b' - e.avg (fun x => mol.tagEnergy (e.leaving x) (e.staying x) • u x) b +
      e.avg f b) ∈ shiftedGraph mol q L := by
  obtain ⟨g, hg⟩ := h.memH1
  have h1 := e.hasH1Gradient_average b.isTest hg
  have hw := memLp_tagEnergy mol e hg
  set w : Config n → ℂ := fun x => mol.tagEnergy (e.leaving x) (e.staying x) • u x with hwd
  set z := e.avg u b' - e.avg w b + e.avg f b with hz
  have int : ∀ {b : Config n → ℝ} {v : Config n → ℂ}, IsTest b → LocallyIntegrable v volume →
      Integrable fun x => b x • v x := fun hb hv =>
    hv.integrable_smul_left_of_hasCompactSupport hb.smooth.continuous hb.compact
  have h2 : ∀ η, IsTest η → ∫ y, (mol.hamiltonian η y - L * η y) • e.average b u y =
      ∫ y, η y • z.toFun y := by
    intro η hη
    have h0 : LocallyIntegrable u volume := hg.memLp.locallyIntegrable (by norm_num)
    have h3 : z.toFun =ᵐ[volume] fun y =>
        e.average b' u y - e.average b w y + e.average b f y := by
      filter_upwards [Decaying.add_ae (e.avg u b' - e.avg w b) (e.avg f b),
        Decaying.sub_ae (e.avg u b') (e.avg w b), hu.avg_ae b', hT.avg_ae b, hf.avg_ae b]
        with y h4 h5 h6 h7 h8
      rw [hz, h4, Pi.add_apply, h5, Pi.sub_apply, h6, h7, h8]
    have h4 := h.equation _ (e.isTest_mul b.isTest hη)
    have i2 := int (e.isTest_mul b'.isTest hη) h0
    have i3 := int (e.isTest_mul b.isTest hη) (hw.locallyIntegrable (by norm_num))
    have i4 := int (e.isTest_mul b.isTest hη) h.locallyIntegrable
    have i1 : Integrable fun x => (b (e.leaving x) * (mol.hamiltonian η (e.staying x) -
        L * η (e.staying x))) • u x := by
      have j1 : Integrable fun x => (-(1 / 2 : ℝ)) • (b (e.leaving x) * Δ η (e.staying x)) • u x :=
        (int (e.isTest_mul b.isTest hη.laplacian) h0).smul (-(1 / 2 : ℝ))
      have j2 := int (e.isTest_mul b.isTest hη)
        ((memLp_coulombEnergy_staying mol e hg).locallyIntegrable (by norm_num))
      have j3 : Integrable fun x => L • (b (e.leaving x) * η (e.staying x)) • u x :=
        (int (e.isTest_mul b.isTest hη) h0).smul L
      refine ((j1.add j2).sub j3).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Molecule.hamiltonian]
      module
    obtain ⟨-, e1⟩ := e.integral_smul_average_of_integrable
      (η := fun y => mol.hamiltonian η y - L * η y) i1
    obtain ⟨k2, e2⟩ := e.integral_smul_average_of_integrable i2
    obtain ⟨k3, e3⟩ := e.integral_smul_average_of_integrable i3
    obtain ⟨k4, e4⟩ := e.integral_smul_average_of_integrable i4
    have h5 : ∫ y, η y • z.toFun y = ∫ y, (η y • e.average b' u y - η y • e.average b w y +
        η y • e.average b f y) := by
      refine integral_congr_ae (h3.mono fun y hy => ?_)
      simp only [hy, smul_add, smul_sub]
    have k23 : Integrable fun y => η y • e.average b' u y - η y • e.average b w y := k2.sub k3
    rw [h5, integral_add k23 k4, integral_sub k2 k3, e1, e2, e3, e4, ← h4]
    have i12 : Integrable fun x => (b (e.leaving x) * (mol.hamiltonian η (e.staying x) -
        L * η (e.staying x))) • u x - (b' (e.leaving x) * η (e.staying x)) • u x := i1.sub i2
    have h6 : ∀ x, (mol.hamiltonian (fun x => b (e.leaving x) * η (e.staying x)) x -
        (L - 1 / 2 * D ^ 2) * (b (e.leaving x) * η (e.staying x))) • u x =
        (b (e.leaving x) * (mol.hamiltonian η (e.staying x) - L * η (e.staying x))) • u x -
        (b' (e.leaving x) * η (e.staying x)) • u x +
        (b (e.leaving x) * η (e.staying x)) • w x := fun x => by
      rw [hamiltonian_mul mol e b.smooth hη.smooth, hb]
      simp only [hwd]
      module
    simp only [h6]
    rw [integral_add i12 i3, integral_sub i1 i2]
    abel
  refine ⟨_, _, _, h1.hasH2Laplacian_of_shifted (mol := mol) z.memLp h2, (hu.avg_ae b).symm,
    ae_of_all _ fun y => ?_⟩
  simp only [Molecule.shifted]
  module

end Equation

end Division

end MolecularGround
