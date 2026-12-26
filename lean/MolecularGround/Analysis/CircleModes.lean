module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Fixed

/-!
# Modes of a finite dimensional space under reflections of a circle

The characters `θ ↦ e^{imθ}` are linearly independent, so for each `z ≠ 0` there is a linear
functional with the value `z^m` at each of them (`exists_evaluation`). Let `T θ` be reflections with
`T θ ∘ T φ = T (θ - φ) ∘ T 0`. A finite dimensional space of functions that is invariant under all
`T θ` contains finitely many functions `w m` with `u ∘ T θ = ∑ e^{imθ} w m` (`exists_modes`).
-/

open MeasureTheory Filter Topology

@[expose] public noncomputable section

namespace MolecularGround

/-- The character `θ ↦ e^{imθ}`. -/
def character (m : ℤ) (θ : ℝ) : ℂ := Complex.exp (m * θ * Complex.I)

lemma character_add (m : ℤ) (θ φ : ℝ) : character m (θ + φ) = character m θ * character m φ := by
  rw [character, character, character, ← Complex.exp_add]
  push_cast
  ring_nf

lemma character_ne_zero (m : ℤ) (θ : ℝ) : character m θ ≠ 0 := Complex.exp_ne_zero _

lemma character_zero_right (m : ℤ) : character m 0 = 1 := by simp [character]

lemma character_add_left (m n : ℤ) : character (m + n) = character m * character n := by
  funext θ
  rw [Pi.mul_apply, character, character, character, ← Complex.exp_add]
  push_cast
  ring_nf

lemma character_injective : Function.Injective character := fun m n h => by
  by_contra hmn
  have h0 : ((m : ℂ) - n) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hmn)
  have h1 := congrFun h (Real.pi / (m - n))
  have h2 : character m (Real.pi / (m - n)) = character n (Real.pi / (m - n)) * -1 := by
    rw [character, character, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [h1] at h2
  have h3 := character_ne_zero n (Real.pi / (m - n))
  exact h3 (by linear_combination h2 / 2)

lemma linearIndependent_character : LinearIndependent ℂ character := by
  let χ : ℤ → Multiplicative ℝ →* ℂ := fun m =>
    { toFun := fun θ => character m θ.toAdd
      map_one' := character_zero_right m
      map_mul' := fun θ φ => character_add m _ _ }
  have h1 : Function.Injective χ := fun m n h =>
    character_injective (funext fun θ => DFunLike.congr_fun h (Multiplicative.ofAdd θ))
  exact (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp χ h1

/-- The evaluation of trigonometric polynomials at a point `z ≠ 0` of the plane. -/
theorem exists_evaluation (z : ℂ) : ∃ Λ : (ℝ → ℂ) →ₗ[ℂ] ℂ, ∀ m : ℤ, Λ (character m) = z ^ m := by
  obtain ⟨Λ, hΛ⟩ := ((Module.Basis.span linearIndependent_character).constr ℂ
    fun m : ℤ => z ^ m).exists_extend
  refine ⟨Λ, fun m => ?_⟩
  have h1 := LinearMap.congr_fun hΛ (Module.Basis.span linearIndependent_character m)
  rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
    Module.Basis.span_apply] at h1
  exact h1

/-- Finitely many points determine the functions in a space of finite dimension. -/
lemma exists_interpolation {X : Type*} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] :
    ∃ (s : Finset X) (L : s → V), ∀ v ∈ V, ∀ x,
      v x = ∑ y : s, v y * (L y).1 x := by
  classical
  let K : Finset X → Submodule ℂ V := fun s =>
    LinearMap.ker (LinearMap.pi fun y : s => (LinearMap.proj y.1).comp V.subtype)
  have hK : ∀ s v, v ∈ K s ↔ ∀ y ∈ s, v.1 y = 0 := fun s v => by
    simp [K, funext_iff]
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule ℂ V))
    (Set.range K) ⟨_, ∅, rfl⟩
  have h0 : ∀ v ∈ K s, v = 0 := fun v hv => by
    by_contra hv0
    obtain ⟨x, hx⟩ : ∃ x, v.1 x ≠ 0 := by
      by_contra! h
      exact hv0 (Subtype.ext (funext h))
    refine hs (K (insert x s)) ⟨_, rfl⟩ (lt_of_le_of_ne (fun w hw => ?_) fun h => ?_)
    · exact (hK _ _).2 fun y hy => (hK _ _).1 hw y (Finset.mem_insert_of_mem hy)
    · rw [← h] at hv
      exact hx ((hK _ _).1 hv x (Finset.mem_insert_self x s))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.pi fun y : s => (LinearMap.proj y.1).comp V.subtype)
    (LinearMap.ker_eq_bot'.2 fun v hv => h0 v hv)
  refine ⟨s, fun y => g fun j => if y = j then 1 else 0, fun v hv x => ?_⟩
  have h1 := LinearMap.congr_fun hg ⟨v, hv⟩
  rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ g] at h1
  have h2 := congrFun (congrArg Subtype.val h1) x
  simp only [LinearMap.id_apply] at h2
  rw [← h2]
  simp [Finset.sum_apply]

/-- **The modes of a function.** -/
theorem exists_modes {X : Type*} {V : Submodule ℂ (X → ℂ)} [FiniteDimensional ℂ V] {T : ℝ → X → X}
    (hper : ∀ θ y, T (θ + 2 * Real.pi) y = T θ y) (hT : ∀ θ φ y, T θ (T φ y) = T (θ - φ) (T 0 y))
    (h0 : ∀ y, T 0 (T 0 y) = y) (hc : ∀ v ∈ V, ∀ y, Continuous fun θ => v (T θ y))
    (hV : ∀ v ∈ V, ∀ θ, (fun y => v (T θ y)) ∈ V) {u : X → ℂ} (hu : u ∈ V) :
    ∃ (F : Finset ℤ) (w : ℤ → X → ℂ), (∀ m, w m ∈ V) ∧
      (∀ m θ y, w m (T θ y) = character (-m) θ * w m (T 0 y)) ∧
      ∀ θ y, u (T θ y) = ∑ m ∈ F, character m θ * w m y := by
  classical
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hp : ∀ y, Function.Periodic (fun θ => u (T θ y)) (2 * Real.pi) := fun y θ =>
    congrArg u (hper θ y)
  let f : X → C(AddCircle (2 * Real.pi), ℂ) := fun y =>
    ⟨(hp y).lift, continuous_coinduced_dom.2 (hc u hu y)⟩
  have hf : ∀ y (θ : ℝ), f y θ = u (T θ y) := fun y θ => (hp y).lift_coe θ
  have hchar : ∀ (m : ℤ) (θ : ℝ), fourier m (θ : AddCircle (2 * Real.pi)) = character m θ :=
    fun m θ => by
      rw [fourier_coe_apply, character]
      congr 1
      push_cast
      field_simp
  have hint : ∀ m {g : AddCircle (2 * Real.pi) → ℂ}, Continuous g →
      Integrable (fun θ => fourier (-m) θ * g θ) AddCircle.haarAddCircle := fun m g hg =>
    ((map_continuous (fourier (-m))).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let w : ℤ → X → ℂ := fun m y => fourierCoeff (f y) m
  obtain ⟨s, L, hL⟩ := exists_interpolation V
  have hwL : ∀ m x, w m x = ∑ y : s, w m y * (L y).1 x := fun m x => by
    have h1 : (f x : AddCircle (2 * Real.pi) → ℂ) = fun θ => ∑ y : s, f y θ * (L y).1 x := by
      funext θ
      induction θ using QuotientAddGroup.induction_on with
      | H θ => simpa only [hf] using hL _ (hV u hu θ) x
    simp only [w, fourierCoeff]
    rw [h1]
    simp only [smul_eq_mul, Finset.mul_sum, ← mul_assoc]
    refine (integral_finsetSum _ fun (y : s) _ =>
      (hint m (f y).continuous).mul_const ((L y).1 x)).trans ?_
    exact Finset.sum_congr rfl fun y _ => integral_mul_const _ _
  have hwV : ∀ m, w m ∈ V := fun m => by
    rw [show w m = ∑ y : s, w m y • (L y).1 by
      funext x; rw [hwL m x, Finset.sum_apply]; rfl]
    exact V.sum_mem fun y _ => V.smul_mem _ (L y).2
  have hwT : ∀ m φ x, w m (T φ x) = character (-m) φ * w m (T 0 x) := fun m φ x => by
    have h1 : ∀ θ, f (T φ x) θ = f (T 0 x) (θ - φ) := fun θ => by
      induction θ using QuotientAddGroup.induction_on with
      | H θ =>
        rw [← AddCircle.coe_sub, hf, hf, hT]
    simp only [w, fourierCoeff, h1]
    rw [← integral_add_right_eq_self _ (φ : AddCircle (2 * Real.pi)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    induction θ using QuotientAddGroup.induction_on with
    | H θ =>
      simp only [add_sub_cancel_right, smul_eq_mul]
      rw [← AddCircle.coe_add, hchar, hchar, character_add]
      ring
  have hfin : ∀ x, {m | w m (T 0 x) ≠ 0}.Finite := fun x => by
    let Φ : V →ₗ[ℂ] ℝ → ℂ := (LinearMap.pi fun φ => LinearMap.proj (T φ x)).comp V.subtype
    have h1 : ∀ m : {m | w m (T 0 x) ≠ 0}, character (-m) ∈ LinearMap.range Φ := fun m =>
      ⟨(w m (T 0 x))⁻¹ • ⟨w m, hwV m⟩, funext fun φ => by
        change (w m (T 0 x))⁻¹ * w m (T φ x) = _
        rw [hwT m φ x, mul_left_comm, inv_mul_cancel₀ m.2, mul_one]⟩
    have h2 : LinearIndependent ℂ fun m : {m | w m (T 0 x) ≠ 0} =>
        (⟨character (-m), h1 m⟩ : LinearMap.range Φ) := by
      refine LinearIndependent.of_comp (LinearMap.range Φ).subtype ?_
      exact linearIndependent_character.comp (fun m : {m | w m (T 0 x) ≠ 0} => -m.1)
        fun m n h => Subtype.ext (neg_injective h)
    have := h2.finite
    exact Set.toFinite _
  refine ⟨Finset.univ.biUnion fun y : s => (hfin (T 0 y)).toFinset, w, hwV, hwT, fun θ y => ?_⟩
  have h2 : ∀ m ∉ Finset.univ.biUnion fun y : s => (hfin (T 0 y)).toFinset, w m = 0 :=
    fun m hm => by
      have h3 : ∀ y : s, w m y = 0 := fun y => by
        by_contra h4
        refine hm (Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 ?_⟩)
        rwa [Set.mem_ofPred_eq, h0]
      funext x
      rw [hwL m x]
      simp [h3]
  have h4 := has_pointwise_sum_fourier_series_of_summable (f := f y)
    (summable_of_ne_finset_zero fun m hm => congrFun (h2 m hm) y) θ
  rw [← hf, h4.unique (hasSum_sum_of_ne_finset_zero fun m hm => by
    rw [show fourierCoeff (f y) m = 0 from congrFun (h2 m hm) y, zero_smul])]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hchar, smul_eq_mul, mul_comm]

end MolecularGround
