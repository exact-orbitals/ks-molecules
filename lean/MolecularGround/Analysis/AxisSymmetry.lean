module

public import MolecularGround.Analysis.AxisReflections
public import MolecularGround.Analysis.LevelChains

/-!
# The complex reflection of a molecule on a line

Let all nuclei lie on the axis `n` of the frame `𝓐`, and let `z ≠ 0`. The functions
`θ ↦ u ∘ axisReflection θ` with `u` in a level are trigonometric polynomials in `θ`. Their values at
`e^{iθ} = z` define a linear map `σ` (`complexReflection`). It takes each level to itself, it keeps
the value at the origin, and `σ² = 1` on the levels. If `σ` fixes the coordinate `ζ · y`, then it
commutes with multiplication by `ζ · y` between two levels (`IsLevelPart.complexReflection`), since
this holds for each reflection with the coordinate `ζ · T_θ y`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {b b' : ℝ} {𝓐 : Frame} {Λ : (ℝ → ℂ) →ₗ[ℂ] ℂ} {z : ℂ}
  {H H' : ℝ → R3 → ℂ} {u : R3 → ℂ}

/-! ## Families of functions that are trigonometric polynomials in the angle -/

/-- The sums `∑ e^{imθ} h_m` with decaying functions `h_m`. -/
def trigFamilies : Submodule ℂ (ℝ → R3 → ℂ) :=
  Submodule.span ℂ {H | ∃ (m : ℤ) (h : expDecaying), H = fun θ y => character m θ * h.1 y}

/-- The value of a family under a functional on functions of the angle. -/
def evalFamily (Λ : (ℝ → ℂ) →ₗ[ℂ] ℂ) : (ℝ → R3 → ℂ) →ₗ[ℂ] (R3 → ℂ) where
  toFun H y := Λ fun θ => H θ y
  map_add' H H' := funext fun y => Λ.map_add (fun θ => H θ y) fun θ => H' θ y
  map_smul' c H := funext fun y => Λ.map_smul c fun θ => H θ y

lemma evalFamily_character (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m) (m : ℤ) (h : R3 → ℂ) :
    evalFamily Λ (fun θ y => character m θ * h y) = z ^ m • h := funext fun y => by
  have h1 := Λ.map_smul (h y) (character m)
  rw [hΛ, smul_eq_mul, mul_comm] at h1
  refine Eq.trans (congrArg Λ (funext fun θ => ?_)) h1
  exact mul_comm _ _

lemma apply_mem_of_trigFamilies (hH : H ∈ trigFamilies) (θ : ℝ) : H θ ∈ expDecaying := by
  induction hH using Submodule.span_induction with
  | mem H hH => obtain ⟨m, h, rfl⟩ := hH; exact expDecaying.smul_mem (character m θ) h.2
  | zero => exact expDecaying.zero_mem
  | add H H' _ _ h h' => exact expDecaying.add_mem h h'
  | smul c H _ h => exact expDecaying.smul_mem c h

lemma evalFamily_mem (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m) (hH : H ∈ trigFamilies) :
    evalFamily Λ H ∈ expDecaying := by
  induction hH using Submodule.span_induction with
  | mem H hH =>
    obtain ⟨m, h, rfl⟩ := hH
    rw [evalFamily_character hΛ]
    exact expDecaying.smul_mem _ h.2
  | zero => rw [map_zero]; exact expDecaying.zero_mem
  | add H H' _ _ h h' => rw [map_add]; exact expDecaying.add_mem h h'
  | smul c H _ h => rw [map_smul]; exact expDecaying.smul_mem c h

/-- Multiplication by a character and a polynomial. -/
lemma character_mul_mem (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m) (hz : z ≠ 0) (m : ℤ)
    (p : MvPolynomial (Fin 3) ℂ) (hH : H ∈ trigFamilies) :
    (fun θ y => character m θ * evalAt p y * H θ y) ∈ trigFamilies ∧
      evalFamily Λ (fun θ y => character m θ * evalAt p y * H θ y) =
        fun y => z ^ m * evalAt p y * evalFamily Λ H y := by
  have key : ∀ {H H' : ℝ → R3 → ℂ}, (fun θ y => character m θ * evalAt p y * (H + H') θ y) =
      (fun θ y => character m θ * evalAt p y * H θ y) +
        fun θ y => character m θ * evalAt p y * H' θ y := by
    intro H H'; funext θ y; exact mul_add _ _ _
  have key' : ∀ {c : ℂ} {H : ℝ → R3 → ℂ}, (fun θ y => character m θ * evalAt p y * (c • H) θ y) =
      c • fun θ y => character m θ * evalAt p y * H θ y := by
    intro c H; funext θ y; exact mul_left_comm _ _ _
  induction hH using Submodule.span_induction with
  | mem H hH =>
    obtain ⟨n, h, rfl⟩ := hH
    have h1 : (fun θ y => character m θ * evalAt p y * (character n θ * h.1 y)) =
        fun θ y => character (m + n) θ * (mulPolynomial p h).1 y := by
      funext θ y
      rw [character_add_left]
      change _ = character m θ * character n θ * (evalAt p y * h.1 y)
      ring
    rw [h1]
    refine ⟨Submodule.subset_span ⟨_, _, rfl⟩, ?_⟩
    rw [evalFamily_character hΛ, evalFamily_character hΛ, zpow_add₀ hz]
    funext y
    change z ^ m * z ^ n * (evalAt p y * h.1 y) = z ^ m * evalAt p y * (z ^ n * h.1 y)
    ring
  | zero =>
    have h1 : (fun θ y => character m θ * evalAt p y * (0 : ℝ → R3 → ℂ) θ y) = 0 := by
      funext θ y; exact mul_zero _
    rw [h1, map_zero]
    exact ⟨trigFamilies.zero_mem, by funext y; exact (mul_zero _).symm⟩
  | add H H' _ _ h h' =>
    rw [key, map_add, map_add, h.2, h'.2]
    exact ⟨trigFamilies.add_mem h.1 h'.1, by funext y; exact (mul_add _ _ _).symm⟩
  | smul c H _ h =>
    rw [key', map_smul, map_smul, h.2]
    exact ⟨trigFamilies.smul_mem c h.1, by funext y; exact (mul_left_comm _ _ _)⟩

/-- The functional and the integral can be exchanged. -/
lemma evalFamily_integral (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m) (hH : H ∈ trigFamilies)
    {g : R3 → ℂ} (hg : MemLp g 2 volume) :
    Λ (fun θ => ∫ y, g y * H θ y) = ∫ y, g y * evalFamily Λ H y := by
  have hint : ∀ {f : R3 → ℂ}, f ∈ expDecaying → Integrable (fun y => g y * f y) volume :=
    fun hf => hg.integrable_mul (memLp_of_mem_expDecaying hf)
  induction hH using Submodule.span_induction with
  | mem H hH =>
    obtain ⟨m, h, rfl⟩ := hH
    have h1 : ∀ c : ℂ, ∫ y, g y * (c * h.1 y) = c * ∫ y, g y * h.1 y := fun c => by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => mul_left_comm _ _ _)
    simp only [evalFamily_character hΛ, h1, Pi.smul_apply, smul_eq_mul]
    have h2 := Λ.map_smul (∫ y, g y * h.1 y) (character m)
    rw [hΛ, smul_eq_mul, mul_comm] at h2
    exact Eq.trans (congrArg Λ (funext fun θ => mul_comm _ _)) h2
  | zero =>
    simp only [map_zero, Pi.zero_apply, mul_zero, integral_zero]
    exact map_zero Λ
  | add H H' hH hH' h h' =>
    simp only [map_add, Pi.add_apply, mul_add]
    rw [integral_add (hint (evalFamily_mem hΛ hH)) (hint (evalFamily_mem hΛ hH')), ← h, ← h',
      ← map_add]
    exact congrArg Λ (funext fun θ => integral_add (hint (apply_mem_of_trigFamilies hH θ))
      (hint (apply_mem_of_trigFamilies hH' θ)))
  | smul c H _ h =>
    have h1 : ∀ f : R3 → ℂ, ∫ y, g y * (c * f y) = c * ∫ y, g y * f y := fun f => by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => mul_left_comm _ _ _)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, h1]
    rw [← h, ← smul_eq_mul, ← map_smul]
    rfl

/-! ## The coordinate `ζ · y` -/

/-- A linear form that the complex reflection fixes. -/
def IsAxisForm (𝓐 : Frame) (z : ℂ) (ζ : Fin 3 → ℂ) : Prop :=
  ∃ a c : ℂ, ∀ y : R3, ∑ i, ζ i * y i = a * 𝓐.ξ y + a * z * 𝓐.η y + c * 𝓐.t y

/-- Multiplication by a linear form of the reflected point. -/
lemma linearForm_mul_mem (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m) (hz : z ≠ 0) (a b c : ℂ)
    (hH : H ∈ trigFamilies) :
    (fun θ y => (a * 𝓐.ξ (𝓐.axisReflection θ y) + b * 𝓐.η (𝓐.axisReflection θ y) +
      c * 𝓐.t (𝓐.axisReflection θ y)) * H θ y) ∈ trigFamilies ∧
    evalFamily Λ (fun θ y => (a * 𝓐.ξ (𝓐.axisReflection θ y) + b * 𝓐.η (𝓐.axisReflection θ y) +
      c * 𝓐.t (𝓐.axisReflection θ y)) * H θ y) =
        fun y => (a * (z * 𝓐.η y) + b * (z⁻¹ * 𝓐.ξ y) + c * 𝓐.t y) * evalFamily Λ H y := by
  have hform : ∀ (a : ℂ) (v : Fin 3 → ℂ) (y : R3),
      evalAt (linearFactor fun i => a * v i) y = a * linearForm v y := fun a v y => by
    rw [evalAt_linearFactor, linearForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  obtain ⟨h1, h1'⟩ := character_mul_mem hΛ hz 1 (linearFactor fun i => a * 𝓐.ζ' i) hH
  obtain ⟨h2, h2'⟩ := character_mul_mem hΛ hz (-1) (linearFactor fun i => b * 𝓐.ζ i) hH
  obtain ⟨h3, h3'⟩ := character_mul_mem hΛ hz 0 (linearFactor fun i => c * 𝓐.n i) hH
  have h4 := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1' h2') h3'
  simp only [← map_add] at h4
  convert And.intro (trigFamilies.add_mem (trigFamilies.add_mem h1 h2) h3) h4 using 2
  · funext θ y
    simp only [Pi.add_apply, hform, 𝓐.ξ_axisReflection, 𝓐.η_axisReflection, 𝓐.t_axisReflection]
    rw [show character 0 θ = 1 by simp [character]]
    simp only [Frame.ξ, Frame.η, Frame.t]
    ring
  · congr 1
    funext θ y
    simp only [Pi.add_apply, hform, 𝓐.ξ_axisReflection, 𝓐.η_axisReflection, 𝓐.t_axisReflection]
    rw [show character 0 θ = 1 by simp [character]]
    simp only [Frame.ξ, Frame.η, Frame.t]
    ring
  · funext y
    simp only [Pi.add_apply, hform, zpow_one, zpow_neg, zpow_zero]
    simp only [Frame.ξ, Frame.η, Frame.t]
    ring

lemma IsAxisForm.pow_mul_mem {ζ : Fin 3 → ℂ} (hζ : IsAxisForm 𝓐 z ζ)
    (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m) (hz : z ≠ 0) (hH : H ∈ trigFamilies) (k : ℕ) :
    (fun θ y => (∑ i, ζ i * (𝓐.axisReflection θ y) i) ^ k * H θ y) ∈ trigFamilies ∧
      evalFamily Λ (fun θ y => (∑ i, ζ i * (𝓐.axisReflection θ y) i) ^ k * H θ y) =
        fun y => (∑ i, ζ i * y i) ^ k * evalFamily Λ H y := by
  obtain ⟨a, c, h⟩ := hζ
  induction k with
  | zero =>
    exact ⟨by simpa only [pow_zero, one_mul] using hH, by simp only [pow_zero, one_mul]⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := linearForm_mul_mem (𝓐 := 𝓐) hΛ hz a (a * z) c ih.1
    simp only [← h] at h1 h2
    simp only [pow_succ', mul_assoc]
    refine ⟨h1, h2.trans (funext fun y => ?_)⟩
    rw [ih.2, show a * z * (z⁻¹ * 𝓐.ξ y) = a * 𝓐.ξ y by field_simp]
    linear_combination -((∑ i, ζ i * y i) ^ k * evalFamily Λ H y) * h y

/-! ## The complex reflection -/

/-- The complex reflection `σ`. -/
def complexReflection (𝓐 : Frame) (Λ : (ℝ → ℂ) →ₗ[ℂ] ℂ) : (R3 → ℂ) →ₗ[ℂ] (R3 → ℂ) where
  toFun u := evalFamily Λ fun θ y => u (𝓐.axisReflection θ y)
  map_add' u v := (evalFamily Λ).map_add (fun θ y => u (𝓐.axisReflection θ y))
    fun θ y => v (𝓐.axisReflection θ y)
  map_smul' c u := (evalFamily Λ).map_smul c fun θ y => u (𝓐.axisReflection θ y)

/-- The value at the origin does not change. -/
lemma complexReflection_zero (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m) (u : R3 → ℂ) :
    complexReflection 𝓐 Λ u 0 = u 0 := by
  have h1 := Λ.map_smul (u 0) (character 0)
  rw [hΛ, zpow_zero, smul_eq_mul, mul_one] at h1
  refine Eq.trans (congrArg Λ (funext fun θ => ?_)) h1
  change u (𝓐.axisReflection θ 0) = u 0 * character 0 θ
  rw [map_zero, show character 0 θ = 1 by simp [character], mul_one]

section Level

variable (hO : OneElectronLevels) (hb : b < 0)
  (hax : ∀ a θ, 𝓐.axisReflection θ (mol.position a) = mol.position a)
include hO hb hax

/-- **The modes of a function in a level.** -/
theorem IsInLevel.exists_axis_modes (hu : IsInLevel mol b u) :
    ∃ (F : Finset ℤ) (w : ℤ → R3 → ℂ), (∀ m, IsInLevel mol b (w m)) ∧
      (∀ m θ y, w m (𝓐.axisReflection θ y) = character (-m) θ * w m (𝓐.axisReflection 0 y)) ∧
      ∀ θ y, u (𝓐.axisReflection θ y) = ∑ m ∈ F, character m θ * w m y := by
  have := levelFunctions_finiteDimensional hO mol hb
  exact exists_modes (V := levelFunctions mol b) (T := fun θ => 𝓐.axisReflection θ)
    𝓐.axisReflection_periodic 𝓐.axisReflection_axisReflection (𝓐.axisReflection_self 0)
    (fun v hv y => (IsInLevel.continuous hv).comp (𝓐.continuous_axisReflection y))
    (fun v hv θ => IsInLevel.comp_isometry hv _ fun a => hax a θ) hu

lemma IsInLevel.mem_trigFamilies (hu : IsInLevel mol b u) :
    (fun θ y => u (𝓐.axisReflection θ y)) ∈ trigFamilies := by
  obtain ⟨F, w, hw, -, h⟩ := hu.exists_axis_modes hO hb hax
  have h1 : (fun θ y => u (𝓐.axisReflection θ y)) =
      ∑ m ∈ F, fun θ y => character m θ * w m y := by
    funext θ y
    rw [h, Finset.sum_apply, Finset.sum_apply]
  rw [h1]
  exact trigFamilies.sum_mem fun m _ => Submodule.subset_span
    ⟨m, ⟨w m, fastDecaying_le hb ((hw m).mem_fastDecaying hO hb)⟩, rfl⟩

variable (hΛ : ∀ m : ℤ, Λ (character m) = z ^ m)
include hΛ

omit hO hb hax in
lemma complexReflection_eq_sum {F : Finset ℤ} {w : ℤ → R3 → ℂ}
    (h : ∀ θ y, u (𝓐.axisReflection θ y) = ∑ m ∈ F, character m θ * w m y) :
    complexReflection 𝓐 Λ u = ∑ m ∈ F, z ^ m • w m := by
  have h1 : (fun θ y => u (𝓐.axisReflection θ y)) =
      ∑ m ∈ F, fun θ y => character m θ * w m y := by
    funext θ y
    rw [h, Finset.sum_apply, Finset.sum_apply]
  change evalFamily Λ (fun θ y => u (𝓐.axisReflection θ y)) = _
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun m _ => evalFamily_character hΛ m _

lemma IsInLevel.complexReflection (hu : IsInLevel mol b u) :
    IsInLevel mol b (complexReflection 𝓐 Λ u) := by
  obtain ⟨F, w, hw, -, h⟩ := hu.exists_axis_modes hO hb hax
  rw [complexReflection_eq_sum hΛ h]
  exact (levelFunctions mol b).sum_mem fun m _ => (levelFunctions mol b).smul_mem _ (hw m)

/-- The complex reflection is an involution of each level. -/
lemma complexReflection_complexReflection (hz : z ≠ 0) (hu : IsInLevel mol b u) :
    complexReflection 𝓐 Λ (complexReflection 𝓐 Λ u) = u := by
  obtain ⟨F, w, -, hw, h⟩ := hu.exists_axis_modes hO hb hax
  rw [complexReflection_eq_sum hΛ h, map_sum]
  have h1 : ∀ m, complexReflection 𝓐 Λ (w m) =
      z ^ (-m) • fun y => w m (𝓐.axisReflection 0 y) := fun m => by
    rw [← evalFamily_character hΛ]
    exact congrArg (evalFamily Λ) (funext fun θ => funext fun y => hw m θ y)
  funext y
  have h2 := h 0 (𝓐.axisReflection 0 y)
  rw [𝓐.axisReflection_self] at h2
  rw [h2, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, h1, smul_smul, ← zpow_add₀ hz, add_neg_cancel, zpow_zero, one_smul,
    character_zero_right, one_mul]

/-- **The complex reflection commutes with multiplication by `ζ · y` between two levels.** -/
theorem IsLevelPart.complexReflection {ζ : Fin 3 → ℂ} (hζ : IsAxisForm 𝓐 z ζ) (hz : z ≠ 0)
    (hb' : b' < 0) {k : ℕ} {v : R3 → ℂ} (hu : IsInLevel mol b u)
    (hv : IsLevelPart mol b' (fun y => (∑ i, ζ i * y i) ^ k * u y) v) :
    IsLevelPart mol b' (fun y => (∑ i, ζ i * y i) ^ k * complexReflection 𝓐 Λ u y)
      (MolecularGround.complexReflection 𝓐 Λ v) := by
  have hmem : ∀ {u}, IsInLevel mol b u →
      MemLp (fun y : R3 => (∑ i, ζ i * y i) ^ k * u y) 2 volume := fun {u} hu => by
    rw [← mulPolynomial_pow ζ k ⟨u, fastDecaying_le hb (hu.mem_fastDecaying hO hb)⟩]
    exact memLp_of_mem_expDecaying (Subtype.property _)
  have hσ := hu.complexReflection hO hb hax hΛ
  obtain ⟨hv1, hv2⟩ := (isLevelPart_iff (hmem hu)).1 hv
  refine (isLevelPart_iff (hmem hσ)).2 ⟨hv1.complexReflection hO hb' hax hΛ, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hζ.pow_mul_mem hΛ hz (hu.mem_trigFamilies hO hb hax) k
  have h3 := hv1.mem_trigFamilies hO hb' hax
  have hw' : MemLp (fun y => starRingEnd ℂ (w y)) 2 volume := hw.memLp.star
  have h4 := evalFamily_integral hΛ h1 hw'
  have h5 := evalFamily_integral hΛ h3 hw'
  rw [h2] at h4
  have h6 : ∀ θ, ∫ y, starRingEnd ℂ (w y) *
      ((∑ i, ζ i * (𝓐.axisReflection θ y) i) ^ k * u (𝓐.axisReflection θ y)) =
        ∫ y, starRingEnd ℂ (w y) * v (𝓐.axisReflection θ y) := fun θ => by
    have h7 : ∀ f : R3 → ℂ, ∫ y, starRingEnd ℂ (w y) * f (𝓐.axisReflection θ y) =
        ∫ y, inner ℂ (w (𝓐.axisReflection θ y)) (f y) := fun f => by
      rw [← (𝓐.axisReflection θ).measurePreserving.integral_comp
        (𝓐.axisReflection θ).toHomeomorph.measurableEmbedding]
      simp only [𝓐.axisReflection_self, RCLike.inner_apply, mul_comm]
    rw [h7 fun y => (∑ i, ζ i * y i) ^ k * u y, h7]
    rcases IsInLevel.comp_isometry (.inr hw) (𝓐.axisReflection θ) fun a => hax a θ with h8 | h8
    · have h9 : ∀ y, w (𝓐.axisReflection θ y) = 0 := congrFun h8
      simp only [h9, inner_zero_left]
    · exact hv2 _ h8
  simp only [h6] at h4
  simp only [RCLike.inner_apply, mul_comm _ (starRingEnd ℂ (w _))]
  exact h4.symm.trans h5

end Level

end MolecularGround
