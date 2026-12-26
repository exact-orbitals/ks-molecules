module

public import MolecularGround.Analysis.BoundedGradient
public import MolecularGround.Analysis.Factors
public import MolecularGround.Analysis.FiniteRank
public import MolecularGround.Analysis.VariationProducts

/-!
# The energy form of a linear functional on variations

Let `ℓ` be a linear functional. On the functions in `H¹` that are bounded by a multiple of `√ρ`
(`rootDomain`) it gives the form `q(a, b) = ½ ∫ ∇a·∇b - ℓ(a b / ρ)` (`exists_energyForm`). The form
is extended to all functions, since the finite rank variations ask for a bilinear map on all
functions. Only its values on `rootDomain` matter.

A rotation of the orbitals of occupation two keeps the density and the kinetic energy
(`DensityMatrix.IsRotation.hasDensity`, `DensityMatrix.IsRotation.exists_gradient`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround

variable {ρ : R3 → ℝ}

/-- The functions in `H¹` that are bounded by a multiple of `√ρ`. -/
@[expose] def rootDomain (ρ : R3 → ℝ) : Submodule ℝ (R3 → ℝ) where
  carrier := {a | (∃ ga, HasH1Gradient a ga) ∧ ∃ C, ∀ᵐ x, a x ^ 2 ≤ C * ρ x}
  zero_mem' := ⟨⟨fun _ _ => 0, MemLp.zero, fun _ => MemLp.zero, fun η _ i => by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨⟨ga, ha⟩, C, hC⟩ ⟨⟨gb, hb⟩, C', hC'⟩
    refine ⟨⟨_, ha.add hb⟩, 2 * C + 2 * C', ?_⟩
    filter_upwards [hC, hC'] with x hx hx'
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (a x - b x)]
  smul_mem' := by
    rintro c a ⟨⟨ga, ha⟩, C, hC⟩
    refine ⟨⟨_, ha.const_smul c⟩, c ^ 2 * C, hC.mono fun x hx => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg c)

/-- **The energy form.** -/
theorem exists_energyForm (ρ : R3 → ℝ) (ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ) :
    ∃ q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ, ∀ a ∈ rootDomain ρ, ∀ b ∈ rootDomain ρ, ∀ ga gb,
      HasH1Gradient a ga → HasH1Gradient b gb →
        q a b = 1 / 2 * (∫ x, ∑ i, ga i x * gb i x) - ℓ fun x => a x * b x / ρ x := by
  choose G hG using fun a : rootDomain ρ => a.2.1
  let v : rootDomain ρ → rootDomain ρ → ℝ := fun a b =>
    1 / 2 * (∫ x, ∑ i, G a i x * G b i x) - ℓ fun x => a.1 x * b.1 x / ρ x
  have hv : ∀ (a b : rootDomain ρ) {ga gb}, HasH1Gradient a.1 ga → HasH1Gradient b.1 gb →
      v a b = 1 / 2 * (∫ x, ∑ i, ga i x * gb i x) - ℓ fun x => a.1 x * b.1 x / ρ x :=
    fun a b ga gb ha hb => by
      have h1 : ∫ x, ∑ i, G a i x * G b i x = ∫ x, ∑ i, ga i x * gb i x := by
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.2 fun i => (hG a).gradient_ae_eq ha .rfl i,
          ae_all_iff.2 fun i => (hG b).gradient_ae_eq hb .rfl i] with x hx hx'
        simp only [hx, hx']
      simp only [v, h1]
  have hi : ∀ a b : rootDomain ρ, Integrable fun x => ∑ i, G a i x * G b i x := fun a b =>
    integrable_finsetSum _ fun i _ => ((hG a).memLp_gradient i).integrable_mul
      ((hG b).memLp_gradient i)
  have hs : ∀ a b, v a b = v b a := fun a b => by simp only [v, mul_comm]
  have hadd : ∀ a a' b, v (a + a') b = v a b + v a' b := fun a a' b => by
    have h1 : (fun x => (a + a').1 x * b.1 x / ρ x) =
        (fun x => a.1 x * b.1 x / ρ x) + fun x => a'.1 x * b.1 x / ρ x := by
      ext x
      simp only [Submodule.coe_add, Pi.add_apply]
      ring
    rw [hv (a + a') b ((hG a).add (hG a')) (hG b), h1, map_add]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [integral_add (hi a b) (hi a' b)]
    simp only [v]
    ring
  have hsmul : ∀ (c : ℝ) a b, v (c • a) b = c • v a b := fun c a b => by
    have h1 : (fun x => (c • a).1 x * b.1 x / ρ x) = c • fun x => a.1 x * b.1 x / ρ x := by
      ext x
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hv (c • a) b ((hG a).const_smul c) (hG b), h1, map_smul]
    simp only [smul_eq_mul, mul_assoc, ← Finset.mul_sum, integral_const_mul, v]
    ring
  obtain ⟨P, hP⟩ := LinearMap.exists_extend (LinearMap.id : rootDomain ρ →ₗ[ℝ] rootDomain ρ)
  have hP : ∀ a (ha : a ∈ rootDomain ρ), P a = ⟨a, ha⟩ := fun a ha =>
    LinearMap.congr_fun hP ⟨a, ha⟩
  refine ⟨(LinearMap.mk₂ ℝ v hadd hsmul (fun a b b' => by rw [hs, hadd, hs b, hs b'])
    fun c a b => by rw [hs, hsmul, hs b]).compl₁₂ P P, fun a ha b hb ga gb h h' => ?_⟩
  rw [LinearMap.compl₁₂_apply, hP a ha, hP b hb, LinearMap.mk₂_apply]
  exact hv ⟨a, ha⟩ ⟨b, hb⟩ h h'

/-! ## Rotations -/

section Rotation

variable {N : ℕ} {γ γ' : DensityMatrix ℝ N} {F : Finset ℕ}

/-- A sum with weights that are equal to two on `F` depends only on the sum of the terms in `F`. -/
lemma hasSum_congr_of_eq_two {n p p' : ℕ → ℝ} (hF : ∀ i ∈ F, n i = 2)
    (h1 : ∑ i ∈ F, p' i = ∑ i ∈ F, p i) (h2 : ∀ i ∉ F, p' i = p i) {S : ℝ}
    (h : HasSum (fun i => n i * p i) S) : HasSum (fun i => n i * p' i) S := by
  have h3 : ∑ i ∈ F, (n i * p' i - n i * p i) = 0 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [← mul_zero 2, ← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hF i hi, mul_sub]
  have h4 := (hasSum_sum_of_ne_finset_zero (s := F) (f := fun i => n i * p' i - n i * p i)
    fun i hi => by rw [h2 i hi, sub_self]).add h
  simpa only [h3, zero_add, sub_add_cancel] using h4

namespace DensityMatrix.IsRotation

lemma orbital_eq (h : γ.IsRotation γ' F) :
    ∃ U : Matrix F F ℝ, U * U.transpose = 1 ∧ γ'.orbital = rotate F U γ.orbital := by
  obtain ⟨-, -, h1, U, hU, h2⟩ := h
  refine ⟨U, hU, funext fun i => ?_⟩
  by_cases hi : i ∈ F
  · rw [h2 ⟨i, hi⟩, rotate_mem ⟨i, hi⟩]
  · rw [h1 i hi, rotate_notMem hi]

/-- A rotation keeps the density. -/
lemma hasDensity (h : γ.IsRotation γ' F) (hρ : γ.HasDensity ρ) : γ'.HasDensity ρ := by
  obtain ⟨U, hU, hφ⟩ := h.orbital_eq
  filter_upwards [hρ] with x hx
  rw [h.2.1, hφ]
  refine hasSum_congr_of_eq_two (F := F) (fun i hi => (h.1 i).1 hi) ?_
    (fun i hi => by rw [rotate_notMem hi]) hx
  have h1 := sum_sq_rotate (φ := γ.orbital) hU (LinearMap.proj x)
  simpa only [Real.norm_eq_abs, sq_abs, LinearMap.proj_apply] using h1

/-- A rotation keeps the kinetic energy. -/
lemma exists_gradient (h : γ.IsRotation γ' F) {T : ℝ} (hT : γ.HasKineticEnergy T) :
    ∃ g : ℕ → Fin 3 → R3 → ℝ,
      (∀ i, γ'.occupation i ≠ 0 → HasH1Gradient (γ'.orbital i) (g i)) ∧
      HasSum (fun i => γ'.occupation i * (1 / 2 * ∫ x, ∑ a, ‖g i a x‖ ^ 2)) T := by
  obtain ⟨U, hU, hφ⟩ := h.orbital_eq
  obtain ⟨g, hg, hT⟩ := hT
  have hF : ∀ i ∈ F, γ.occupation i ≠ 0 := fun i hi => by rw [(h.1 i).1 hi]; exact two_ne_zero
  have hg' : ∀ i, γ.occupation i ≠ 0 →
      HasH1Gradient (rotate F U γ.orbital i) (rotate F U g i) := fun i hi => by
    by_cases hiF : i ∈ F
    · have h1 := HasH1Gradient.sum (Finset.univ (α := F)) fun j _ =>
        (hg j (hF j j.2)).const_smul (U ⟨i, hiF⟩ j)
      rw [rotate_mem ⟨i, hiF⟩, rotate_mem ⟨i, hiF⟩]
      convert h1 using 1
      · ext x
        simp
      · ext a x
        simp
    · rw [rotate_notMem hiF, rotate_notMem hiF]
      exact hg i hi
  refine ⟨rotate F U g, fun i hi => ?_, ?_⟩
  · rw [hφ]
    exact hg' i (h.2.1 ▸ hi)
  rw [h.2.1]
  refine hasSum_congr_of_eq_two (F := F) (fun i hi => (h.1 i).1 hi) ?_
    (fun i hi => by rw [rotate_notMem hi]) hT
  have hi : ∀ {φ : R3 → ℝ} {dφ : Fin 3 → R3 → ℝ}, HasH1Gradient φ dφ →
      Integrable fun x => ∑ a, ‖dφ a x‖ ^ 2 := fun hd =>
    integrable_finsetSum _ fun a _ => (hd.memLp_gradient a).integrable_norm_pow two_ne_zero
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← integral_finsetSum _ fun i hiF => hi (hg' i (hF i hiF)),
    ← integral_finsetSum _ fun i hiF => hi (hg i (hF i hiF))]
  congr 2
  ext x
  rw [Finset.sum_comm, Finset.sum_comm (s := F)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := sum_sq_rotate (φ := g) hU
    ((LinearMap.proj x : (R3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ (LinearMap.proj a : (Fin 3 → R3 → ℝ) →ₗ[ℝ] _))
  simpa only [Real.norm_eq_abs, sq_abs, LinearMap.comp_apply, LinearMap.proj_apply] using h1

end DensityMatrix.IsRotation

end Rotation

end MolecularGround
