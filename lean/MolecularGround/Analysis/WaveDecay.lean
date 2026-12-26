module

public import MolecularGround.Analysis.WaveLimits
public import MolecularGround.Analysis.ExpansionWeight

/-!
# Decay against waves along a linear vector field

Let `V` be a linear map of `ℝ^ι` and let `T a = div (a V)`. If a functional `Q` satisfies
`|Q (Tⁱ a)| ≤ sup |a|` for all `i ≤ n`, then its values on the waves `cos (ρ η · x + θ)` with the
amplitude `⟨η, V x⟩^{2N} b` decay like `ρ^{-N}` for `N ≤ n` (`exists_along_wave_le`), because
`ρ ⟨η, V x⟩` is the derivative of the phase along `V`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace Real

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝒞 K : Set (EuclideanSpace ℝ ι)}

namespace OpenTest

variable (h𝒞 : IsOpen 𝒞) (V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)

omit [DecidableEq ι] in
lemma contDiffOn_component (i : ι) : ContDiffOn ℝ ∞ (fun x => V x i) 𝒞 :=
  (contDiff_euclidean.1 V.contDiff i).contDiffOn

/-- The divergence `div (a V)`. -/
def along : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 :=
  ∑ i, deriv 𝒞 i ∘ₗ mul h𝒞 (contDiffOn_component V i)

lemma along_apply (a : OpenTest 𝒞) :
    along h𝒞 V a = ∑ i, deriv 𝒞 i (mul h𝒞 (contDiffOn_component V i) a) := by
  simp [along]

lemma isTestOp_along : IsTestOp (along h𝒞 V) :=
  .sum h𝒞 fun i _ => (IsTestOp.deriv h𝒞 i).comp (.mul h𝒞 _)

/-- The product rule. -/
lemma along_mul {f g : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffOn ℝ ∞ f 𝒞)
    (hg : ContDiffOn ℝ ∞ g 𝒞) (hfg : ∀ x ∈ 𝒞, fderiv ℝ f x (V x) = g x) (a : OpenTest 𝒞) :
    along h𝒞 V (mul h𝒞 hf a) = mul h𝒞 hf (along h𝒞 V a) + mul h𝒞 hg a := by
  have h1 : ∀ i, deriv 𝒞 i (mul h𝒞 (contDiffOn_component V i) (mul h𝒞 hf a)) =
      mul h𝒞 hf (deriv 𝒞 i (mul h𝒞 (contDiffOn_component V i) a)) +
        mul h𝒞 (contDiffOn_partialDeriv h𝒞 hf i) (mul h𝒞 (contDiffOn_component V i) a) :=
    fun i => by
      rw [← deriv_mul]
      congr 1
      exact Subtype.ext (funext fun x => mul_left_comm _ _ _)
  simp only [along_apply, h1, Finset.sum_add_distrib, map_sum]
  congr 1
  refine ext_of_mem fun x hx => ?_
  rw [sum_apply, mul_apply, ← hfg x hx, fderiv_apply_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_apply, smul_eq_mul]
  ring

/-- The product with `⟨η, V x⟩`. -/
def phase (η : EuclideanSpace ℝ ι) : OpenTest 𝒞 →ₗ[ℝ] OpenTest 𝒞 :=
  mul h𝒞 (contDiff_const.inner ℝ V.contDiff).contDiffOn (f := fun x => ⟪η, V x⟫_ℝ)

omit [DecidableEq ι] in
@[simp] lemma phase_apply (η : EuclideanSpace ℝ ι) (a : OpenTest 𝒞) (x : EuclideanSpace ℝ ι) :
    phase h𝒞 V η a x = ⟪η, V x⟫_ℝ * a x := rfl

omit [DecidableEq ι] in
lemma phase_pow_apply (η : EuclideanSpace ℝ ι) (a : OpenTest 𝒞) (x : EuclideanSpace ℝ ι) (n : ℕ) :
    (phase h𝒞 V η ^ n) a x = ⟪η, V x⟫_ℝ ^ n * a x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, phase_apply, ih, pow_succ', mul_assoc]

lemma along_phase (η : EuclideanSpace ℝ ι) (a : OpenTest 𝒞) :
    along h𝒞 V (phase h𝒞 V η a) = phase h𝒞 V η (along h𝒞 V a) + phase h𝒞 (V.comp V) η a :=
  along_mul h𝒞 V _ _ (fun x _ => by
    have h1 : HasFDerivAt (fun x => ⟪η, V x⟫_ℝ) ((innerSL ℝ η).comp V) x :=
      ((innerSL ℝ η).comp V).hasFDerivAt
    rw [h1.fderiv]
    rfl) a

lemma along_phase_pow (η : EuclideanSpace ℝ ι) (a : OpenTest 𝒞) (n : ℕ) :
    along h𝒞 V ((phase h𝒞 V η ^ (n + 1)) a) = (phase h𝒞 V η ^ n)
      (phase h𝒞 V η (along h𝒞 V a) + ((n : ℝ) + 1) • phase h𝒞 (V.comp V) η a) := by
  induction n with
  | zero => simp [along_phase]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, along_phase, ih]
    refine Subtype.ext (funext fun x => ?_)
    simp only [add_apply, phase_apply, phase_pow_apply, smul_apply]
    push_cast
    ring

/-- The derivative of a wave along `V`. -/
lemma along_mulWave (η : EuclideanSpace ℝ ι) (ρ θ : ℝ) (a : OpenTest 𝒞) :
    ρ • (phase h𝒞 V η a).mulWave (ρ • η) (θ + π / 2) =
      along h𝒞 V (a.mulWave (ρ • η) θ) - (along h𝒞 V a).mulWave (ρ • η) θ := by
  have h1 := along_mul h𝒞 V (contDiff_wave (ρ • η) θ).contDiffOn
    (g := fun x => ρ * ⟪η, V x⟫_ℝ * wave (ρ • η) (θ + π / 2) x)
    ((contDiff_const.mul (contDiff_const.inner ℝ V.contDiff)).mul
      (contDiff_wave _ _)).contDiffOn (fun x _ => by
        rw [fderiv_apply_eq_sum]
        simp only [partialDeriv_wave, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
        ring) a
  refine eq_sub_of_add_eq' (Eq.trans ?_ h1.symm)
  refine Subtype.ext (funext fun x => ?_)
  simp only [add_apply, smul_apply, mulWave_apply, phase_apply, mul_apply]
  ring

end OpenTest

omit [DecidableEq ι] in
/-- A sum of functions with bounded derivatives. -/
lemma DerivBound.sum {F κ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq ι] {k : ℕ}
    {s : Finset κ} {a : κ → EuclideanSpace ℝ ι → F} {M : κ → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (h : ∀ i, DerivBound k (M i) (a i)) :
    DerivBound k (∑ i ∈ s, M i) fun x => ∑ i ∈ s, a i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    clear h
    induction k with
    | zero => exact fun x => by simp
    | succ k ih =>
      refine ⟨ih, fun i => ?_⟩
      have h1 : partialDeriv i (fun _ : EuclideanSpace ℝ ι => (0 : F)) = fun _ => 0 := by
        funext x
        simp [partialDeriv]
      rw [h1]
      exact ih
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add (ha i) (ContDiff.sum fun j _ => ha j) ih

/-- The bounds for the product with `⟨η, V x⟩` are uniform in `η`. -/
lemma exists_derivBound_phase (h𝒞 : IsOpen 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞)
    (V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (k : ℕ) : ∃ C, 0 ≤ C ∧
      ∀ (η : EuclideanSpace ℝ ι) (a : OpenTest 𝒞) (M : ℝ), ‖η‖ ≤ 1 → (∀ x ∉ K, a x = 0) →
        DerivBound k M a → (∀ x ∉ K, OpenTest.phase h𝒞 V η a x = 0) ∧
          DerivBound k (C * M) (OpenTest.phase h𝒞 V η a) := by
  choose C hC0 hC using fun i => exists_derivBound_smul (F := ℝ) h𝒞 hK hK𝒞 k
    (OpenTest.contDiffOn_component (𝒞 := 𝒞) V i)
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun η a M hη ha hM => ⟨fun x hx => by
    rw [OpenTest.phase_apply, ha x hx, mul_zero], ?_⟩⟩
  have h0 := hM.nonneg
  have h1 : (OpenTest.phase h𝒞 V η a : EuclideanSpace ℝ ι → ℝ) =
      fun x => ∑ i, η i • (V x i • a x) := by
    funext x
    rw [OpenTest.phase_apply, PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  rw [h1, Finset.sum_mul]
  have h2 : ∀ i, ContDiff ℝ ∞ fun x => V x i • a x := fun i =>
    (contDiff_euclidean.1 V.contDiff i).smul a.smooth
  have h3 : ∀ i, ContDiff ℝ ∞ fun x => η i • (V x i • a x) := fun i => by
    simpa only [smul_eq_mul] using contDiff_const.mul (h2 i)
  refine DerivBound.sum h3 fun i =>
    ((hC i a M a.smooth ha hM).const_smul (η i) (h2 i)).mono ?_
  exact mul_le_of_le_one_left (mul_nonneg (hC0 i) h0) ((PiLp.norm_apply_le η i).trans hη)

/-- **Decay against waves along a vector field.** -/
theorem exists_along_wave_le (h𝒞 : IsOpen 𝒞) (hK : IsCompact K) (hK𝒞 : K ⊆ 𝒞)
    (V : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (n : ℕ) : ∀ N i : ℕ, i + N ≤ n →
      ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ Q : OpenTest 𝒞 →ₗ[ℝ] ℂ, (∀ j ≤ n, ∀ (a : OpenTest 𝒞) (M : ℝ),
        (∀ x ∉ K, a x = 0) → (∀ x, |a x| ≤ M) → ‖Q ((OpenTest.along h𝒞 V ^ j) a)‖ ≤ M) →
          ∀ η : EuclideanSpace ℝ ι, ‖η‖ ≤ 1 → ∀ ρ ≥ 0, ∀ (θ : ℝ) (b : OpenTest 𝒞) (M : ℝ),
            (∀ x ∉ K, b x = 0) → DerivBound k M b → ρ ^ N * ‖Q ((OpenTest.along h𝒞 V ^ i)
              (((OpenTest.phase h𝒞 V η ^ (2 * N)) b).mulWave (ρ • η) θ))‖ ≤ C * M
  | 0, i, hi => by
    refine ⟨0, 1, zero_le_one, fun Q hQ η _ ρ _ θ b M hb hM => ?_⟩
    rw [pow_zero, one_mul, one_mul, mul_zero, pow_zero, one_apply_eq_self]
    refine hQ i (by omega) _ M (fun x hx => ?_) fun x => ?_
    · rw [OpenTest.mulWave_apply, hb x hx, mul_zero]
    · rw [OpenTest.mulWave_apply, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_wave_le _ _ _)).trans (hM x)
  | N + 1, i, hi => by
    obtain ⟨k₁, C₁, hC₁, h1⟩ := exists_along_wave_le h𝒞 hK hK𝒞 V n N (i + 1) (by omega)
    obtain ⟨k₂, C₂, hC₂, h2⟩ := exists_along_wave_le h𝒞 hK hK𝒞 V n N i (by omega)
    obtain ⟨B₁, hB₁, h3⟩ := exists_derivBound_phase h𝒞 hK hK𝒞 V k₁
    obtain ⟨B₂, hB₂, h4⟩ := exists_derivBound_phase h𝒞 hK hK𝒞 V k₂
    obtain ⟨B₃, hB₃, h5⟩ := exists_derivBound_phase h𝒞 hK hK𝒞 (V.comp V) k₂
    obtain ⟨k₃, B₄, hB₄, h6⟩ := (OpenTest.isTestOp_along h𝒞 V).bound K hK hK𝒞 k₂
    set s : ℝ := ((2 * N : ℕ) : ℝ) + 1 with hs
    have hs0 : 0 ≤ s := by positivity
    refine ⟨max k₁ (max k₂ k₃), C₁ * B₁ + C₂ * (B₂ * B₄ + s * B₃), by positivity,
      fun Q hQ η hη ρ hρ θ b M hb hM => ?_⟩
    have g1 := h3 η b M hη hb (hM.antitone (le_max_left _ _))
    have g2 := h6 b M hb (hM.antitone ((le_max_right _ _).trans (le_max_right _ _)))
    have g3 := h4 η _ _ hη g2.1 g2.2
    have g4 := h5 η b M hη hb (hM.antitone ((le_max_left _ _).trans (le_max_right _ _)))
    set u := OpenTest.phase h𝒞 V η b with hu
    set w := OpenTest.phase h𝒞 V η (OpenTest.along h𝒞 V b) +
      s • OpenTest.phase h𝒞 (V.comp V) η b with hw
    have g5 : ∀ x ∉ K, w x = 0 := fun x hx => by
      rw [hw, OpenTest.add_apply, OpenTest.smul_apply, g3.1 x hx, g4.1 x hx, mul_zero, add_zero]
    have g6 : DerivBound k₂ ((B₂ * B₄ + s * B₃) * M) w := by
      have g7 := g3.2.add (OpenTest.smooth _)
        (OpenTest.smooth (s • OpenTest.phase h𝒞 (V.comp V) η b))
        (g4.2.const_smul s (OpenTest.smooth _))
      rw [abs_of_nonneg hs0] at g7
      exact g7.mono (le_of_eq (by ring))
    have key : ρ • ((OpenTest.phase h𝒞 V η ^ (2 * (N + 1))) b).mulWave (ρ • η) θ =
        OpenTest.along h𝒞 V (((OpenTest.phase h𝒞 V η ^ (2 * N)) u).mulWave (ρ • η) (θ - π / 2)) -
          ((OpenTest.phase h𝒞 V η ^ (2 * N)) w).mulWave (ρ • η) (θ - π / 2) := by
      have g8 := OpenTest.along_mulWave h𝒞 V η ρ (θ - π / 2)
        ((OpenTest.phase h𝒞 V η ^ (2 * N + 1)) b)
      rw [sub_add_cancel, OpenTest.along_phase_pow, pow_succ] at g8
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, pow_succ']
      exact g8
    have g9 := h1 Q hQ η hη ρ hρ (θ - π / 2) u _ g1.1 g1.2
    have g10 := h2 Q hQ η hη ρ hρ (θ - π / 2) w _ g5 g6
    have g11 : (ρ : ℂ) * Q ((OpenTest.along h𝒞 V ^ i)
        (((OpenTest.phase h𝒞 V η ^ (2 * (N + 1))) b).mulWave (ρ • η) θ)) =
        Q ((OpenTest.along h𝒞 V ^ (i + 1))
          (((OpenTest.phase h𝒞 V η ^ (2 * N)) u).mulWave (ρ • η) (θ - π / 2))) -
        Q ((OpenTest.along h𝒞 V ^ i)
          (((OpenTest.phase h𝒞 V η ^ (2 * N)) w).mulWave (ρ • η) (θ - π / 2))) := by
      rw [← Complex.real_smul, ← map_smul, ← map_smul, key, map_sub, map_sub, pow_succ,
        mul_apply_eq_comp]
    have g12 := congrArg norm g11
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ] at g12
    rw [pow_succ, mul_assoc, g12]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    exact (add_le_add g9 g10).trans (le_of_eq (by ring))

end MolecularGround
