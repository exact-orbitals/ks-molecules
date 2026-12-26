module

public import MolecularGround.Analysis.PartialDeriv

/-!
# Test functions on an open set

`openTests 𝒞` is the space of the real test functions with support in the open set `𝒞`. An operator
on this space is a differential operator with smooth coefficients (`IsTestOp`) if it loses only
finitely many derivatives, does not enlarge the support, and has an adjoint that acts on the smooth
functions on `𝒞`. Multiplications by smooth functions, partial derivatives, sums and products are
such operators.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Bounds for derivatives -/

/-- All partial derivatives of `a` up to the order `k` are at most `M`. -/
def DerivBound : ℕ → ℝ → (EuclideanSpace ℝ ι → F) → Prop
  | 0, M, a => ∀ x, ‖a x‖ ≤ M
  | k + 1, M, a => DerivBound k M a ∧ ∀ i, DerivBound k M (partialDeriv i a)

namespace DerivBound

variable {k k' : ℕ} {M M' : ℝ} {a b : EuclideanSpace ℝ ι → F}

omit [Fintype ι] in
lemma norm_le : ∀ {k : ℕ} {a : EuclideanSpace ℝ ι → F}, DerivBound k M a → ∀ x, ‖a x‖ ≤ M
  | 0, _, h => h
  | _ + 1, _, h => norm_le h.1

omit [Fintype ι] in
lemma nonneg (h : DerivBound k M a) : 0 ≤ M := (norm_nonneg _).trans (h.norm_le 0)

omit [Fintype ι] in
lemma mono (hM : M ≤ M') : ∀ {k : ℕ} {a : EuclideanSpace ℝ ι → F},
    DerivBound k M a → DerivBound k M' a
  | 0, _, h => fun x => (h x).trans hM
  | _ + 1, _, h => ⟨mono hM h.1, fun i => mono hM (h.2 i)⟩

omit [Fintype ι] in
lemma of_succ (h : DerivBound (k + 1) M a) : DerivBound k M a := h.1

omit [Fintype ι] in
lemma antitone (hk : k ≤ k') (h : DerivBound k' M a) : DerivBound k M a := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih h.1

lemma add : ∀ {k : ℕ} {a b : EuclideanSpace ℝ ι → F}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
    DerivBound k M a → DerivBound k M' b → DerivBound k (M + M') fun x => a x + b x
  | 0, _, _, _, _, h, h' => fun x => (norm_add_le _ _).trans (add_le_add (h x) (h' x))
  | _ + 1, a, b, ha, hb, h, h' => by
    refine ⟨add ha hb h.1 h'.1, fun i => ?_⟩
    have h1 : partialDeriv i (fun x => a x + b x) =
        fun x => partialDeriv i a x + partialDeriv i b x := funext fun x =>
      partialDeriv_add (ha.differentiable (by simp) x) (hb.differentiable (by simp) x) i
    rw [h1]
    exact add (contDiff_partialDeriv ha i) (contDiff_partialDeriv hb i) (h.2 i) (h'.2 i)

lemma const_smul (c : ℝ) : ∀ {k : ℕ} {a : EuclideanSpace ℝ ι → F}, ContDiff ℝ ∞ a →
    DerivBound k M a → DerivBound k (|c| * M) fun x => c • a x
  | 0, _, _, h => fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)
  | _ + 1, a, ha, h => by
    refine ⟨const_smul c ha h.1, fun i => ?_⟩
    have h1 : partialDeriv i (fun x => c • a x) = fun x => c • partialDeriv i a x := funext fun x =>
      by simp [partialDeriv, fderiv_fun_const_smul (ha.differentiable (by simp) x)]
    rw [h1]
    exact const_smul c (contDiff_partialDeriv ha i) (h.2 i)

end DerivBound

/-! ## Smooth functions on an open set -/

section Local

variable {𝒞 K : Set (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] in
/-- The product of a function that is smooth on `𝒞` with a smooth function that vanishes off a
closed part of `𝒞` is smooth. -/
lemma contDiff_smul_of_support {f : EuclideanSpace ℝ ι → ℝ} {a : EuclideanSpace ℝ ι → F}
    (h𝒞 : IsOpen 𝒞) (hf : ContDiffOn ℝ ∞ f 𝒞) (hK : IsClosed K) (hK𝒞 : K ⊆ 𝒞)
    (ha : ContDiff ℝ ∞ a) (haK : ∀ x ∉ K, a x = 0) : ContDiff ℝ ∞ fun x => f x • a x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ K
  · exact (hf.contDiffAt (h𝒞.mem_nhds (hK𝒞 hx))).smul ha.contDiffAt
  · have h : (fun x => f x • a x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      rw [haK y hy, smul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq h

lemma partialDeriv_smul_of_support {f : EuclideanSpace ℝ ι → ℝ} {a : EuclideanSpace ℝ ι → F}
    (h𝒞 : IsOpen 𝒞) (hf : ContDiffOn ℝ ∞ f 𝒞) (hK : IsClosed K) (hK𝒞 : K ⊆ 𝒞)
    (ha : ContDiff ℝ ∞ a) (haK : ∀ x ∉ K, a x = 0) (i : ι) (x : EuclideanSpace ℝ ι) :
    partialDeriv i (fun x => f x • a x) x =
      f x • partialDeriv i a x + partialDeriv i f x • a x := by
  by_cases hx : x ∈ K
  · exact partialDeriv_smul ((hf.contDiffAt (h𝒞.mem_nhds (hK𝒞 hx))).differentiableAt (by simp))
      (ha.differentiable (by simp) x) i
  · rw [partialDeriv_eq_zero_of_notMem hK (fun y hy => by rw [haK y hy, smul_zero]) i x hx,
      partialDeriv_eq_zero_of_notMem hK haK i x hx, haK x hx, smul_zero, smul_zero, add_zero]

/-- A smooth factor changes bounds for derivatives only by a constant. -/
lemma exists_derivBound_smul (h𝒞 : IsOpen 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) (k : ℕ) :
    ∀ {f : EuclideanSpace ℝ ι → ℝ}, ContDiffOn ℝ ∞ f 𝒞 → ∃ C, 0 ≤ C ∧
      ∀ (a : EuclideanSpace ℝ ι → F) (M : ℝ), ContDiff ℝ ∞ a → (∀ x ∉ K, a x = 0) →
        DerivBound k M a → DerivBound k (C * M) fun x => f x • a x := by
  induction k with
  | zero =>
    intro f hf
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hK𝒞)
    refine ⟨max C 0, le_max_right _ _, fun a M _ haK h x => ?_⟩
    by_cases hx : x ∈ K
    · rw [norm_smul]
      exact mul_le_mul ((hC x hx).trans (le_max_left _ _)) (h x) (norm_nonneg _) (le_max_right _ _)
    · simp only [haK x hx, smul_zero, norm_zero]
      exact mul_nonneg (le_max_right _ _) ((norm_nonneg _).trans (h x))
  | succ k ih =>
    intro f hf
    obtain ⟨C, hC0, hC⟩ := ih hf
    choose D hD0 hD using fun i => ih (contDiffOn_partialDeriv h𝒞 hf i)
    have hs : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD0 i
    refine ⟨C + ∑ i, D i, by positivity, fun a M ha haK h => ?_⟩
    have hM := h.nonneg
    refine ⟨(hC a M ha haK h.1).mono ?_, fun i => ?_⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) hM
    · rw [funext (partialDeriv_smul_of_support h𝒞 hf hK.isClosed hK𝒞 ha haK i)]
      have h0 := partialDeriv_eq_zero_of_notMem hK.isClosed haK i
      have ha' := contDiff_partialDeriv ha i
      refine (DerivBound.add (contDiff_smul_of_support h𝒞 hf hK.isClosed hK𝒞 ha' h0)
        (contDiff_smul_of_support h𝒞 (contDiffOn_partialDeriv h𝒞 hf i) hK.isClosed hK𝒞 ha haK)
        (hC _ M ha' h0 (h.2 i)) (hD i a M ha haK h.1)).mono ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by
        gcongr
        exact Finset.single_le_sum (fun i _ => hD0 i) (Finset.mem_univ i)) hM

end Local

/-! ## The space of test functions -/

variable (𝒞 : Set (EuclideanSpace ℝ ι))

/-- The space of the real test functions with support in `𝒞`. -/
def openTests : Submodule ℝ (EuclideanSpace ℝ ι → ℝ) where
  carrier := {a | IsTest a ∧ tsupport a ⊆ 𝒞}
  zero_mem' := ⟨⟨contDiff_const, HasCompactSupport.zero⟩, by simp [tsupport_zero]⟩
  add_mem' ha hb := ⟨⟨ha.1.smooth.add hb.1.smooth, ha.1.compact.add hb.1.compact⟩,
    (tsupport_add _ _).trans (Set.union_subset ha.2 hb.2)⟩
  smul_mem' c a ha := ⟨⟨contDiff_const.smul ha.1.smooth, ha.1.compact.smul_left⟩,
    (tsupport_smul_subset_right (fun _ => c) a).trans ha.2⟩

/-- A real test function with support in `𝒞`. -/
abbrev OpenTest : Type _ := ↥(openTests 𝒞)

variable {𝒞}

instance : CoeFun (OpenTest 𝒞) fun _ => EuclideanSpace ℝ ι → ℝ := ⟨Subtype.val⟩

namespace OpenTest

omit [DecidableEq ι] in
lemma isTest (a : OpenTest 𝒞) : IsTest a := a.2.1

omit [DecidableEq ι] in
lemma smooth (a : OpenTest 𝒞) : ContDiff ℝ ∞ a := a.2.1.smooth

omit [DecidableEq ι] in
lemma isCompact (a : OpenTest 𝒞) : IsCompact (tsupport a) := a.2.1.compact

omit [DecidableEq ι] in
lemma eq_zero (a : OpenTest 𝒞) : ∀ x ∉ tsupport a, a x = 0 :=
  fun _ hx => image_eq_zero_of_notMem_tsupport hx

omit [DecidableEq ι] in
lemma mem_of_support {a : EuclideanSpace ℝ ι → ℝ} {K : Set (EuclideanSpace ℝ ι)}
    (ha : ContDiff ℝ ∞ a) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞) (haK : ∀ x ∉ K, a x = 0) :
    a ∈ openTests 𝒞 :=
  ⟨⟨ha, HasCompactSupport.intro hK haK⟩, (closure_minimal (fun x hx => by
    by_contra h
    exact hx (haK x h)) hK.isClosed).trans hK𝒞⟩

/-- Every test function has bounded derivatives. -/
lemma exists_derivBound (k : ℕ) : ∀ a : OpenTest 𝒞, ∃ M, DerivBound k M a := by
  have h : ∀ k : ℕ, ∀ a : EuclideanSpace ℝ ι → ℝ, IsTest a → ∃ M, DerivBound k M a := by
    intro k
    induction k with
    | zero => exact fun a ha => ha.compact.exists_bound_of_continuous ha.smooth.continuous
    | succ k ih =>
      intro a ha
      obtain ⟨M, hM⟩ := ih a ha
      choose N hN using fun i => ih _ (ha.partialDeriv i)
      have h0 : ∀ i, 0 ≤ N i := fun i => (hN i).nonneg
      refine ⟨M + ∑ i, N i, hM.mono (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h0 i)),
        fun i => (hN i).mono ?_⟩
      exact (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left hM.nonneg)
  exact fun a => h k a a.isTest

/-- Multiplication by a function that is smooth on `𝒞`. -/
def mul (h𝒞 : IsOpen 𝒞) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f 𝒞) :
    OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 where
  toFun a := ⟨fun x => f x * a x,
    mem_of_support (contDiff_smul_of_support h𝒞 hf a.isCompact.isClosed a.2.2 a.smooth a.eq_zero)
      a.isCompact a.2.2 fun x hx => by rw [a.eq_zero x hx, mul_zero]⟩
  map_add' a b := Subtype.ext (funext fun x => mul_add _ _ _)
  map_smul' c a := Subtype.ext (funext fun x => mul_left_comm _ _ _)

/-- A partial derivative. -/
def deriv (𝒞 : Set (EuclideanSpace ℝ ι)) (i : ι) : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 where
  toFun a := ⟨partialDeriv i a, mem_of_support (contDiff_partialDeriv a.smooth i) a.isCompact a.2.2
    (partialDeriv_eq_zero_of_notMem a.isCompact.isClosed a.eq_zero i)⟩
  map_add' a b := Subtype.ext (funext fun x => partialDeriv_add
    (a.smooth.differentiable (by simp) x) (b.smooth.differentiable (by simp) x) i)
  map_smul' c a := Subtype.ext (funext fun x => by
    change partialDeriv i (fun x => c • a x) x = c • partialDeriv i a x
    rw [partialDeriv, fderiv_fun_const_smul (a.smooth.differentiable (by simp) x)]
    rfl)

omit [DecidableEq ι] in
@[simp] lemma mul_apply (h𝒞 : IsOpen 𝒞) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f 𝒞)
    (a : OpenTest 𝒞) (x : EuclideanSpace ℝ ι) : (mul h𝒞 hf a) x = f x * a x := rfl

@[simp] lemma deriv_apply (i : ι) (a : OpenTest 𝒞) (x : EuclideanSpace ℝ ι) :
    (deriv 𝒞 i a) x = partialDeriv i a x := rfl

omit [DecidableEq ι] in
/-- The integral against a function that is continuous on `𝒞`. -/
lemma integrable_smul (h𝒞 : IsOpen 𝒞) (a : OpenTest 𝒞) {c : EuclideanSpace ℝ ι → F}
    (hc : ContinuousOn c 𝒞) : Integrable fun x => a x • c x := by
  have h : Continuous fun x => a x • c x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport a
    · exact a.smooth.continuous.continuousAt.smul (hc.continuousAt (h𝒞.mem_nhds (a.2.2 hx)))
    · have h : (fun x => a x • c x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
        rw [a.eq_zero y hy, zero_smul]
      exact continuousAt_const.congr h.symm
  exact h.integrable_of_hasCompactSupport a.isTest.compact.smul_right

end OpenTest

/-! ## Differential operators -/

/-- A differential operator with smooth coefficients: it loses finitely many derivatives, does not
enlarge supports, and has an adjoint on the smooth functions. -/
structure IsTestOp (T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞) : Prop where
  bound : ∀ K, IsCompact K → K ⊆ 𝒞 → ∀ k, ∃ k' C, 0 ≤ C ∧ ∀ (a : OpenTest 𝒞) (M : ℝ),
    (∀ x ∉ K, a x = 0) → DerivBound k' M a →
      (∀ x ∉ K, (T a) x = 0) ∧ DerivBound k (C * M) (T a)
  adjoint : ∀ c : EuclideanSpace ℝ ι → ℂ, ContDiffOn ℝ ∞ c 𝒞 → ∃ c' : EuclideanSpace ℝ ι → ℂ,
    ContDiffOn ℝ ∞ c' 𝒞 ∧ ∀ a : OpenTest 𝒞, ∫ x, (T a) x • c x = ∫ x, a x • c' x

namespace IsTestOp

variable {S T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞}

protected lemma id : IsTestOp (LinearMap.id : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞) where
  bound K _ _ k := ⟨k, 1, zero_le_one, fun a M haK h => ⟨haK, by rwa [one_mul]⟩⟩
  adjoint c hc := ⟨c, hc, fun _ => rfl⟩

lemma comp (hS : IsTestOp S) (hT : IsTestOp T) : IsTestOp (S.comp T) where
  bound K hK hK𝒞 k := by
    obtain ⟨k₁, C₁, h₁, hS'⟩ := hS.bound K hK hK𝒞 k
    obtain ⟨k₂, C₂, h₂, hT'⟩ := hT.bound K hK hK𝒞 k₁
    refine ⟨k₂, C₁ * C₂, by positivity, fun a M haK h => ?_⟩
    obtain ⟨h3, h4⟩ := hT' a M haK h
    rw [mul_assoc]
    exact hS' (T a) _ h3 h4
  adjoint c hc := by
    obtain ⟨c₁, h₁, hS'⟩ := hS.adjoint c hc
    obtain ⟨c₂, h₂, hT'⟩ := hT.adjoint c₁ h₁
    exact ⟨c₂, h₂, fun a => (hS' (T a)).trans (hT' a)⟩

lemma add (h𝒞 : IsOpen 𝒞) (hS : IsTestOp S) (hT : IsTestOp T) : IsTestOp (S + T) where
  bound K hK hK𝒞 k := by
    obtain ⟨k₁, C₁, h₁, hS'⟩ := hS.bound K hK hK𝒞 k
    obtain ⟨k₂, C₂, h₂, hT'⟩ := hT.bound K hK hK𝒞 k
    refine ⟨max k₁ k₂, C₁ + C₂, by positivity, fun a M haK h => ?_⟩
    obtain ⟨h3, h4⟩ := hS' a M haK (h.antitone (le_max_left _ _))
    obtain ⟨h5, h6⟩ := hT' a M haK (h.antitone (le_max_right _ _))
    refine ⟨fun x hx => ?_, ?_⟩
    · change (S a) x + (T a) x = 0
      rw [h3 x hx, h5 x hx, add_zero]
    · rw [add_mul]
      exact h4.add (S a).smooth (T a).smooth h6
  adjoint c hc := by
    obtain ⟨c₁, h₁, hS'⟩ := hS.adjoint c hc
    obtain ⟨c₂, h₂, hT'⟩ := hT.adjoint c hc
    refine ⟨fun x => c₁ x + c₂ x, h₁.add h₂, fun a => ?_⟩
    have h3 : ∀ x, (S + T) a x • c x =
        (S a) x • c x + (T a) x • c x :=
      fun x => add_smul _ _ _
    simp only [h3, smul_add]
    rw [integral_add ((S a).integrable_smul h𝒞 hc.continuousOn)
      ((T a).integrable_smul h𝒞 hc.continuousOn), hS' a, hT' a,
      integral_add (a.integrable_smul h𝒞 h₁.continuousOn) (a.integrable_smul h𝒞 h₂.continuousOn)]

lemma mul (h𝒞 : IsOpen 𝒞) {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f 𝒞) :
    IsTestOp (OpenTest.mul h𝒞 hf) where
  bound K hK hK𝒞 k := by
    obtain ⟨C, hC0, hC⟩ := exists_derivBound_smul (F := ℝ) h𝒞 hK hK𝒞 k hf
    refine ⟨k, C, hC0, fun a M haK h => ⟨fun x hx => ?_, hC a M a.smooth haK h⟩⟩
    rw [OpenTest.mul_apply, haK x hx, mul_zero]
  adjoint c hc := by
    refine ⟨fun x => f x • c x, hf.smul hc, fun a => integral_congr_ae (.of_forall fun x => ?_)⟩
    simp only [OpenTest.mul_apply, smul_smul, mul_comm]

lemma zero : IsTestOp (0 : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞) where
  bound K _ _ k := ⟨k, 0, le_rfl, fun a M _ h => ⟨fun _ _ => rfl, by
    have h1 := h.const_smul 0 a.smooth
    simp only [zero_smul, abs_zero] at h1
    exact h1⟩⟩
  adjoint c _ := ⟨0, contDiffOn_const, fun a => by simp⟩

lemma sum (h𝒞 : IsOpen 𝒞) {κ : Type*} {s : Finset κ} {T : κ → OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞}
    (hT : ∀ i ∈ s, IsTestOp (T i)) : IsTestOp (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hT i (Finset.mem_insert_self i s)).add h𝒞
      (ih fun j hj => hT j (Finset.mem_insert_of_mem hj))

/-- Partial derivatives are differential operators, by integration by parts. -/
lemma deriv (h𝒞 : IsOpen 𝒞) (i : ι) : IsTestOp (OpenTest.deriv 𝒞 i) where
  bound K hK _ k := ⟨k + 1, 1, zero_le_one, fun a M haK h =>
    ⟨partialDeriv_eq_zero_of_notMem hK.isClosed haK i, by
      rw [one_mul]
      exact h.2 i⟩⟩
  adjoint c hc := by
    refine ⟨fun x => -partialDeriv i c x, (contDiffOn_partialDeriv h𝒞 hc i).neg, fun a => ?_⟩
    have h1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)) (v := EuclideanSpace.single i 1)
      (f := a) (f' := partialDeriv i a) (g := c)
      (g' := partialDeriv i c)
      ((OpenTest.deriv 𝒞 i a).integrable_smul h𝒞 hc.continuousOn)
      (a.integrable_smul h𝒞 (contDiffOn_partialDeriv h𝒞 hc i).continuousOn)
      (a.integrable_smul h𝒞 hc.continuousOn)
      (fun x _ => (a.smooth.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)
      (fun x hx => ((hc.contDiffAt (h𝒞.mem_nhds (a.2.2 hx))).differentiableAt
        (by simp)).hasFDerivAt.hasLineDerivAt _)
    simp only [ContinuousLinearMap.lsmul_apply] at h1
    simp only [OpenTest.deriv_apply, smul_neg, integral_neg, h1, neg_neg]

end IsTestOp

end MolecularGround
