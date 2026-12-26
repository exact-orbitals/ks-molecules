module

public import MolecularGround.Analysis.WaveCovers
public import MolecularGround.Analysis.Expansions

/-!
# Decay against waves for sums with logarithms

* `IsGiven Q` says that the functional `Q` on test functions is given by a function.
* The finite sums `expSum Φ` of the expansions are given by functions, and against waves they decay
  faster than every power, with a fixed exponential in `l` (`exists_hasWaveDecay_expSum`).
* The product with `e^{l γ(x)}` changes bounds for derivatives only by an exponential in `l`
  (`exists_derivBound_exp`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Real

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] {𝒞 K : Set (EuclideanSpace ℝ ι)}

/-- The functional is given by a function. -/
def IsGiven (Q : OpenTest 𝒞 → ℂ) : Prop :=
  ∃ G : EuclideanSpace ℝ ι → ℂ, ∀ a : OpenTest 𝒞, Integrable (fun x => a x • G x) ∧
    Q a = ∫ x, a x • G x

namespace IsGiven

variable {Q Q' : OpenTest 𝒞 → ℂ}

lemma zero : IsGiven (0 : OpenTest 𝒞 → ℂ) := ⟨0, fun a => by simp⟩

lemma add (h : IsGiven Q) (h' : IsGiven Q') : IsGiven fun a => Q a + Q' a := by
  obtain ⟨G, h⟩ := h
  obtain ⟨G', h'⟩ := h'
  refine ⟨fun x => G x + G' x, fun a => ⟨?_, ?_⟩⟩
  · simp only [smul_add]
    exact (h a).1.add (h' a).1
  · simp only [smul_add]
    rw [integral_add (h a).1 (h' a).1, (h a).2, (h' a).2]

lemma const_mul (h : IsGiven Q) (c : ℂ) : IsGiven fun a => c * Q a := by
  obtain ⟨G, h⟩ := h
  have h1 : ∀ (a : OpenTest 𝒞) x, a x • (c * G x) = c * (a x • G x) := fun a x =>
    (mul_smul_comm _ _ _).symm
  refine ⟨fun x => c * G x, fun a => ⟨?_, ?_⟩⟩
  · simp only [h1]
    exact (h a).1.const_mul c
  · simp only [h1]
    rw [integral_const_mul, (h a).2]

lemma sub (h : IsGiven Q) (h' : IsGiven Q') : IsGiven fun a => Q a - Q' a := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h.add (h'.const_mul (-1))

lemma sum {κ : Type*} {s : Finset κ} {Q : κ → OpenTest 𝒞 → ℂ} (h : ∀ i ∈ s, IsGiven (Q i)) :
    IsGiven fun a => ∑ i ∈ s, Q i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Such a functional is linear. -/
def toLinear (h : IsGiven Q) : OpenTest 𝒞 →ₗ[ℝ] ℂ where
  toFun := Q
  map_add' a b := by
    obtain ⟨G, h⟩ := h
    rw [(h _).2, (h a).2, (h b).2, ← integral_add (h a).1 (h b).1]
    simp only [OpenTest.add_apply, add_smul]
  map_smul' c a := by
    obtain ⟨G, h⟩ := h
    rw [(h _).2, (h a).2, RingHom.id_apply, ← integral_smul]
    simp only [OpenTest.smul_apply, mul_smul]

@[simp] lemma toLinear_apply (h : IsGiven Q) (a : OpenTest 𝒞) : h.toLinear a = Q a := rfl

end IsGiven

variable [DecidableEq ι]

/-! ## Terms with logarithms -/

/-- The properties of the terms that are used. -/
structure IsLogFamily (Φ : ℝ → OpenTest 𝒞 → ℂ) : Prop where
  given : ∀ l, IsGiven (Φ l)
  continuous : ∀ a, Continuous fun l => Φ l a
  bound : ∀ K, IsCompact K → K ⊆ 𝒞 → ∀ T : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞, IsTestOp T →
    ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, ∀ (a : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a x = 0) → (∀ x, |a x| ≤ M) →
      ‖Φ l (T a)‖ ≤ C * Real.exp l * M

lemma isLogFamily (h𝒞 : IsOpen 𝒞) {Φ : ℝ → OpenTest 𝒞 → ℂ} (h : Φ ∈ regularLog 𝒞 ℂ) :
    IsLogFamily Φ := by
  refine regularLog.induction (P := IsLogFamily) (fun p c v hc => ?_) ?_ (fun Φ Ψ h1 h2 => ?_) h
  · have h1 : ∀ l a, logTerm 𝒞 p c v l a = (((l ^ p : ℝ) : ℂ) * v) * ∫ x, a x • c x :=
      fun l a => by
        rw [logTerm, smul_eq_mul]
        push_cast
        ring
    refine ⟨fun l => ?_, fun a => ?_, fun K hK hK𝒞 T hT => ?_⟩
    · have h2 : IsGiven fun a : OpenTest 𝒞 => ∫ x, a x • c x :=
        ⟨c, fun a => ⟨a.integrable_smul h𝒞 hc.continuousOn, rfl⟩⟩
      have h3 : logTerm 𝒞 p c v l = fun a => (((l ^ p : ℝ) : ℂ) * v) * ∫ x, a x • c x :=
        funext (h1 l)
      rw [h3]
      exact h2.const_mul _
    · simp only [h1]
      fun_prop
    · obtain ⟨c', hc', h2⟩ := hT.adjoint c hc
      obtain ⟨C, hC, h3⟩ := exists_pow_le_exp p one_pos
      set I := ∫ x in K, ‖c' x‖ with hI
      have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
      refine ⟨C * ‖v‖ * I, by positivity, fun l hl a M ha hM => ?_⟩
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      have h4 : ‖∫ x, a x • c' x‖ ≤ I * M := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by
          rw [ha x hx, zero_smul]]
        have i1 : IntegrableOn c' K volume := (hc'.continuousOn.mono hK𝒞).integrableOn_compact hK
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [hI, ← integral_mul_const]
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (i1.norm.mul_const M)
          (ae_of_all _ fun x => ?_)
        simp only [norm_smul, Real.norm_eq_abs]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
      have h5 := h3 l hl
      rw [one_mul] at h5
      rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hl p)]
      calc l ^ p * ‖v‖ * ‖∫ x, a x • c' x‖ ≤ (C * Real.exp l) * ‖v‖ * (I * M) := by gcongr
        _ = _ := by ring
  · refine ⟨fun l => IsGiven.zero, fun a => continuous_const, fun K _ _ T _ =>
      ⟨0, le_rfl, fun l _ a M _ _ => ?_⟩⟩
    simp
  · refine ⟨fun l => (h1.given l).add (h2.given l),
      fun a => (h1.continuous a).add (h2.continuous a), fun K hK hK𝒞 T hT => ?_⟩
    obtain ⟨C, hC, h3⟩ := h1.bound K hK hK𝒞 T hT
    obtain ⟨C', hC', h4⟩ := h2.bound K hK hK𝒞 T hT
    refine ⟨C + C', by positivity, fun l hl a M ha hM => (norm_add_le _ _).trans ?_⟩
    exact (add_le_add (h3 l hl a M ha hM) (h4 l hl a M ha hM)).trans (le_of_eq (by ring))

/-! ## Finite sums -/

variable (Φ : ℤ →₀ regularLog 𝒞 ℂ)

lemma isGiven_expSum (h𝒞 : IsOpen 𝒞) (l : ℝ) : IsGiven (expSum Φ l) := by
  have h1 : expSum Φ l = fun a => ∑ t ∈ Φ.support,
      ((Real.exp (t * l) : ℝ) : ℂ) • (Φ t).1 l a := funext fun a => expSum_apply Φ l a
  rw [h1]
  exact IsGiven.sum fun t _ => ((isLogFamily h𝒞 (Φ t).2).given l).const_mul _

lemma continuous_expSum (h𝒞 : IsOpen 𝒞) (a : OpenTest 𝒞) : Continuous fun l => expSum Φ l a := by
  simp only [expSum_apply]
  refine continuous_finsetSum _ fun t _ => ?_
  have h1 := (isLogFamily h𝒞 (Φ t).2).continuous a
  have h2 : Continuous fun l : ℝ => ((Real.exp (t * l) : ℝ) : ℂ) := by fun_prop
  exact h2.smul h1

/-- **Decay against waves for finite sums**, with one exponential in `l`. -/
theorem exists_hasWaveDecay_expSum (h𝒞 : IsOpen 𝒞) : ∃ B, 0 ≤ B ∧ ∀ K, IsCompact K → K ⊆ 𝒞 →
    ∀ (V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (N : ℕ), HasWaveDecay h𝒞 V K N
      (fun l : Set.Ici (0 : ℝ) => (isGiven_expSum Φ h𝒞 l).toLinear)
      fun l _ => Real.exp (B * l) := by
  set B : ℝ := ∑ t ∈ Φ.support, |(t : ℝ)| + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B, hB0, fun K hK hK𝒞 V N => ?_⟩
  refine hasWaveDecay_of_along h𝒞 hK hK𝒞 (fun _ => Real.exp_pos _) N fun j _ => ?_
  have hT : IsTestOp (OpenTest.along h𝒞 V ^ j) := by
    clear * -
    induction j with
    | zero => exact IsTestOp.id
    | succ j ih =>
      rw [pow_succ]
      exact ih.comp (OpenTest.isTestOp_along h𝒞 V)
  choose C hC h1 using fun t => (isLogFamily h𝒞 (Φ t).2).bound K hK hK𝒞 _ hT
  refine ⟨∑ t ∈ Φ.support, C t, Finset.sum_nonneg fun t _ => hC t, fun l a M ha hM => ?_⟩
  have hl : (0 : ℝ) ≤ l := l.2
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [IsGiven.toLinear_apply, expSum_apply, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (h1 t l hl a M ha hM) (Real.exp_pos _).le).trans ?_
  have h2 : Real.exp (t * l) * Real.exp l ≤ Real.exp (B * l) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : (t : ℝ) ≤ ∑ t ∈ Φ.support, |(t : ℝ)| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun t : ℤ => |(t : ℝ)|) (fun _ _ => abs_nonneg _) ht)
    nlinarith
  have h4 : 0 ≤ C t * M := mul_nonneg (hC t) hM0
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h2 h4).trans
    (le_of_eq (by ring)))

/-! ## Exponential factors -/

omit Φ in
/-- The product with `e^{l γ}`. -/
lemma exists_derivBound_exp (h𝒞 : IsOpen 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞)
    {γ : EuclideanSpace ℝ ι → ℝ} (hγ : ContDiffOn ℝ ∞ γ 𝒞)
    (hl : ∀ l : ℝ, ContDiffOn ℝ ∞ (fun x => Real.exp (l * γ x)) 𝒞) : ∃ Γ, 0 ≤ Γ ∧
      ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ l ≥ 0, ∀ (a : OpenTest 𝒞) (M : ℝ), (∀ x ∉ K, a x = 0) →
        DerivBound k M a →
          DerivBound k (C * (1 + l) ^ k * Real.exp (Γ * l) * M) (OpenTest.mul h𝒞 (hl l) a) := by
  obtain ⟨Γ', hΓ'⟩ := hK.exists_bound_of_continuousOn (hγ.continuousOn.mono hK𝒞)
  refine ⟨max Γ' 0, le_max_right _ _, fun k => ?_⟩
  set Γ := max Γ' 0 with hΓ
  have hΓ0 : 0 ≤ Γ := le_max_right _ _
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun l hl0 a M ha hM x => ?_⟩
    have hM0 := hM.nonneg
    rw [OpenTest.mul_apply, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul,
      one_mul]
    by_cases hx : x ∈ K
    · refine mul_le_mul (Real.exp_le_exp.2 ?_) (hM x) (norm_nonneg _) (Real.exp_pos _).le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans ((hΓ' x hx).trans (le_max_left _ _))) hl0
    · rw [ha x hx, norm_zero, mul_zero]
      positivity
  | succ k ih =>
    obtain ⟨C, hC, h1⟩ := ih
    choose D hD h2 using fun i => exists_derivBound_smul (F := ℝ) h𝒞 hK hK𝒞 k
      (contDiffOn_partialDeriv h𝒞 hγ i)
    have hs : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD i
    refine ⟨C * (1 + ∑ i, D i), by positivity, fun l hl0 a M ha hM => ?_⟩
    have hM0 := hM.nonneg
    have e1 : 1 ≤ (1 + ∑ i, D i) * (1 + l) := by nlinarith
    have e2 : 0 ≤ C * (1 + l) ^ k * Real.exp (Γ * l) * M := by positivity
    refine ⟨(h1 l hl0 a M ha hM.1).mono ?_, fun i => ?_⟩
    · refine (le_mul_of_one_le_right e2 e1).trans (le_of_eq ?_)
      ring
    · have h3 : OpenTest.deriv 𝒞 i (OpenTest.mul h𝒞 (hl l) a) = OpenTest.mul h𝒞 (hl l)
          (OpenTest.deriv 𝒞 i a + l • OpenTest.mul h𝒞 (contDiffOn_partialDeriv h𝒞 hγ i) a) := by
        rw [OpenTest.deriv_mul]
        refine OpenTest.ext_of_mem fun x hx => ?_
        have h4 : partialDeriv i (fun x => Real.exp (l * γ x)) x =
            Real.exp (l * γ x) * (l * partialDeriv i γ x) := by
          have h5 := ((hγ.contDiffAt (h𝒞.mem_nhds hx)).differentiableAt
            (by simp)).hasFDerivAt.const_mul l
          rw [partialDeriv, h5.exp.fderiv]
          rfl
        simp only [OpenTest.add_apply, OpenTest.mul_apply, OpenTest.smul_apply, h4]
        ring
      have h4 : DerivBound k ((1 + ∑ i, D i) * (1 + l) * M) (OpenTest.deriv 𝒞 i a + l •
          OpenTest.mul h𝒞 (contDiffOn_partialDeriv h𝒞 hγ i) a : OpenTest 𝒞) := by
        have h5 := (h2 i a M a.smooth ha hM.1).const_smul l (OpenTest.smooth
          (OpenTest.mul h𝒞 (contDiffOn_partialDeriv h𝒞 hγ i) a))
        refine ((show DerivBound k M (OpenTest.deriv 𝒞 i a) from hM.2 i).add (OpenTest.smooth _)
          (OpenTest.smooth (l • OpenTest.mul h𝒞 (contDiffOn_partialDeriv h𝒞 hγ i) a)) h5).mono ?_
        have h6 := Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ i)
        rw [abs_of_nonneg hl0]
        have h7 : 0 ≤ l * M := mul_nonneg hl0 hM0
        have h8 := mul_le_mul_of_nonneg_right h6 h7
        have h9 : 0 ≤ (∑ i, D i) * M := mul_nonneg hs hM0
        nlinarith
      have h5 : partialDeriv i (OpenTest.mul h𝒞 (hl l) a) =
          (OpenTest.deriv 𝒞 i (OpenTest.mul h𝒞 (hl l) a) : EuclideanSpace ℝ ι → ℝ) := rfl
      rw [h5, h3]
      refine (h1 l hl0 _ _ (fun x hx => ?_) h4).mono (le_of_eq (by ring))
      have h6 : partialDeriv i a x = 0 := partialDeriv_eq_zero_of_notMem hK.isClosed ha i x hx
      simp [ha x hx, h6]

end MolecularGround
