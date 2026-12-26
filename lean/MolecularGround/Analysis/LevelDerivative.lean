module

public import MolecularGround.Analysis.DecayingFunctions
public import MolecularGround.Analysis.Products

/-!
# Derivatives between two levels

Let `u` be an eigenfunction at the level `b`. The projection of `∂u/∂y_a` to a level `b'` is
`b - b'` times the projection of `y_a u`, because the commutator of `h` with `y_a` is `-∂/∂y_a`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {mol : Molecule} {b b' : ℝ} {u : R3 → ℂ}

/-- A coordinate times a test function. -/
theorem IsTest.coord_mul {η : R3 → ℝ} (hη : IsTest η) (a : Fin 3) : IsTest fun y => y a * η y :=
  ⟨by have := hη.smooth; fun_prop, hη.compact.mul_left⟩

theorem oneElectron_coord_mul (mol : Molecule) {η : R3 → ℝ} (hη : IsTest η) (a : Fin 3) (y : R3) :
    mol.oneElectron (fun y => y a * η y) y =
      y a * mol.oneElectron η y - partialDeriv a η y := by
  have h1 : ∀ i, partialDeriv i (fun y : R3 => y a) = fun _ => if i = a then 1 else 0 := fun i => by
    funext y
    have h : fderiv ℝ (fun y : R3 => y a) y = EuclideanSpace.proj a :=
      (EuclideanSpace.proj a : R3 →L[ℝ] ℝ).hasFDerivAt.fderiv
    rw [partialDeriv, h]
    simp [eq_comm]
  have h2 : ContDiff ℝ ∞ fun y : R3 => y a := by fun_prop
  have h3 := laplacian_smul_eq h2 hη.smooth y
  have h4 : Δ (fun y : R3 => y a) y = 0 := by
    rw [laplacian_eq_sum_partialDeriv h2]
    simp [h1, partialDeriv]
  simp only [smul_eq_mul, h1, h4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h3
  rw [Molecule.oneElectron, Molecule.oneElectron, h3]
  ring

/-- A coordinate times an eigenfunction `u` at the level `b` solves an equation at the level `b'`.
The commutator of `h` with `y_a` is `-∂/∂y_a`. -/
theorem IsInLevel.isWeakSolution_coord_mul (hu : IsInLevel mol b u) {g : Fin 3 → R3 → ℂ}
    (hg : HasH1Gradient u g) (b' : ℝ) (a : Fin 3) :
    IsWeakSolution mol b' (fun y => (y a : ℂ) * u y)
      fun y => ((b : ℂ) - b') * (y a * u y) - g a y := fun η hη => by
  have hη' := hη.coord_mul a
  have h1 := isWeakSolution_level hu _ hη'
  have h2 : ∫ y, partialDeriv a η y • u y = -∫ y, η y • g a y := hg.weak η hη a
  have h3 : Integrable fun y => mol.oneElectron (fun y => y a * η y) y • u y :=
    L2Limit.integrable_smul (by simpa using hη'.oneElectron_memLp mol 0) hg.memLp
  have h4 : Integrable fun y => partialDeriv a η y • u y :=
    L2Limit.integrable_smul (hη.partialDeriv a).memLp hg.memLp
  have h5 : Integrable fun y => (y a * η y) • ((0 : ℂ) + b * u y) :=
    L2Limit.integrable_smul hη'.memLp (by simpa using hg.memLp.const_mul (b : ℂ))
  have h6 : Integrable fun y => η y • g a y :=
    L2Limit.integrable_smul hη.memLp (hg.memLp_gradient a)
  calc ∫ y, mol.oneElectron η y • ((y a : ℂ) * u y)
      = ∫ y, (mol.oneElectron (fun y => y a * η y) y • u y + partialDeriv a η y • u y) :=
        integral_congr_ae (ae_of_all _ fun y => by
          beta_reduce
          rw [oneElectron_coord_mul mol hη]
          simp only [Complex.real_smul]
          push_cast
          ring)
    _ = ∫ y, ((y a * η y) • ((0 : ℂ) + b * u y) - η y • g a y) := by
        rw [integral_add h3 h4, h1, h2, integral_sub h5 h6, sub_eq_add_neg]
        rfl
    _ = _ := integral_congr_ae (ae_of_all _ fun y => by
          simp only [Complex.real_smul, smul_eq_mul]
          push_cast
          ring)

/-! ### Projections to a level -/

theorem isLevelPart_iff {f v : R3 → ℂ} (hf : MemLp f 2 volume) :
    IsLevelPart mol b f v ↔ IsInLevel mol b v ∧
      ∀ w, IsBoundState mol b w → ∫ y, inner ℂ (w y) (f y) = ∫ y, inner ℂ (w y) (v y) := by
  refine and_congr_right fun hv => forall₂_congr fun w hw => ?_
  rw [← sub_eq_zero (b := ∫ y, inner ℂ (w y) (v y)),
    ← integral_sub (integrable_inner hw.memLp hf) (integrable_inner hw.memLp hv.memLp)]
  simp only [inner_sub_right]

/-- The projections to a level are the level parts. -/
theorem IsReducedPair.isLevelPart_iff (hO : OneElectronLevels) (hb : b < 0)
    {P R : expDecaying →ₗ[ℂ] expDecaying} (hP : IsReducedPair mol b P R) {f : expDecaying}
    {v : R3 → ℂ} : IsLevelPart mol b f.1 v ↔ v = (P f).1 := by
  have h1 : IsLevelPart mol b f.1 (P f).1 := by
    refine ⟨hP.isInLevel f, fun w hw => ?_⟩
    have h : IsWeakSolution mol b (R f).1 (f - P f).1 := by
      rw [hP.isWeakSolution_iff, hP.projection_inverse, map_sub, map_sub, hP.idem,
        hP.inverse_projection, sub_self, zero_add]
    exact h.orthogonal (memLp_of_mem_expDecaying (R f).2) (memLp_of_mem_expDecaying (f - P f).2)
      (Or.inr hw)
  exact ⟨fun h2 => (exists_unique_levelPart_of_levels hO mol hb
    (memLp_of_mem_expDecaying f.2)).unique h2 h1, fun h => h ▸ h1⟩

/-- The product `ζ · y`. -/
def linearFactor (ζ : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ a, MvPolynomial.C (ζ a) * MvPolynomial.X a

theorem evalAt_linearFactor (ζ : Fin 3 → ℂ) (y : R3) :
    evalAt (linearFactor ζ) y = ∑ a, ζ a * y a := by
  simp [evalAt, linearFactor]

/-- The level part of a derivative. -/
theorem IsInLevel.isLevelPart_derivative {u : expDecaying} (hu : IsInLevel mol b u.1)
    {g : Fin 3 → R3 → ℂ} (hg : HasH1Gradient u.1 g) (ζ : Fin 3 → ℂ) {v : R3 → ℂ} :
    IsLevelPart mol b' (fun y => ∑ a, ζ a * g a y) v ↔
      IsLevelPart mol b' (((b : ℂ) - b') •
        mulPolynomial (linearFactor ζ) u).1 v := by
  have h0 : ∀ a, MemLp (fun y => ζ a * g a y) 2 volume := fun a =>
    (hg.memLp_gradient a).const_mul (ζ a)
  have h1 : ∀ a, MemLp (fun y => (y a : ℂ) * u.1 y) 2 volume := fun a => by
    simpa [mulPolynomial, evalAt] using
      memLp_of_mem_expDecaying (mulPolynomial (MvPolynomial.X a) u).2
  have h2 : MemLp (fun y => ∑ a, ζ a * g a y) 2 volume := memLp_finsetSum _ fun a _ => h0 a
  rw [MolecularGround.isLevelPart_iff h2, MolecularGround.isLevelPart_iff
    (memLp_of_mem_expDecaying (((b : ℂ) - b') • mulPolynomial _ u).2)]
  refine and_congr_right fun _ => forall₂_congr fun w hw => ?_
  suffices h : ∫ y, inner ℂ (w y) (∑ a, ζ a * g a y) = ∫ y, inner ℂ (w y)
      ((((b : ℂ) - b') • mulPolynomial (linearFactor ζ) u).1 y) by
    rw [h]
  have h3 : ∀ a, ∫ y, inner ℂ (w y) (ζ a * g a y) =
      ∫ y, inner ℂ (w y) (ζ a * (((b : ℂ) - b') * (y a * u.1 y))) := fun a => by
    have h4 := (hu.isWeakSolution_coord_mul hg b' a).orthogonal (h1 a)
      (((h1 a).const_mul _).sub (hg.memLp_gradient a)) (Or.inr hw)
    have h5 : ∀ (c : ℂ) (f : R3 → ℂ),
        ∫ y, inner ℂ (w y) (c * f y) = c * ∫ y, inner ℂ (w y) (f y) := fun c f => by
      rw [← integral_const_mul]
      simp only [← smul_eq_mul, inner_smul_right]
    change ∫ y, inner ℂ (w y) (((b : ℂ) - b') * (y a * u.1 y) - g a y) = 0 at h4
    simp only [inner_sub_right] at h4
    rw [integral_sub (integrable_inner hw.memLp ((h1 a).const_mul _))
      (integrable_inner hw.memLp (hg.memLp_gradient a)), sub_eq_zero] at h4
    rw [h5, h5, h4]
  simp only [inner_sum]
  rw [integral_finsetSum _ fun a _ => integrable_inner hw.memLp (h0 a), Finset.sum_congr rfl
    fun a _ => h3 a, ← integral_finsetSum _ fun a _ => integrable_inner hw.memLp
      (((h1 a).const_mul _).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [← inner_sum]
  refine congrArg _ ?_
  change _ = ((b : ℂ) - b') * (evalAt (linearFactor ζ) y * u.1 y)
  rw [evalAt_linearFactor, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

end MolecularGround
