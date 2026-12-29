module

public import MolecularGround.Fractional.TrimerExchangeBridge
public import MolecularGround.Fractional.TrimerHeatIdentity
public import MolecularGround.Analysis.Factors

/-! Removing the alternating eigenstate from the six-mode variational bound. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {mol : Molecule} {A : ℝ} {u l w : Config 3 → ℂ}
    {du dw : Fin 3 × Fin 3 → Config 3 → ℂ}

/-- Subtracting a strong eigenstate preserves the quadratic form shifted to its level. -/
theorem shifted_energy_sub (hu : HasH2Laplacian u du l)
    (he : mol.shifted A u l =ᵐ[volume] 0) (hw : HasH1Gradient w dw) :
    energyForm mol (fun x => w x - u x) (fun i x => dw i x - du i x) -
      A * (∫ x, ‖w x - u x‖ ^ 2) = energyForm mol w dw - A * (∫ x, ‖w x‖ ^ 2) := by
  have hz := hw.sub hu.hasH1Gradient
  have hv := (hw.add hw).sub hu.hasH1Gradient
  have hk (i) := integrable_inner_of_memLp (hu.hasH1Gradient.memLp_gradient i) (hv.memLp_gradient i)
  have hl := integrable_inner_of_memLp hu.memLp_laplacian hv.memLp
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hk i)
  have h₁ := (hw.integrable_kinetic.add (hw.integrable_coulomb mol)).sub
    (hw.integrable_sq.const_mul A)
  have h₂ := (hz.integrable_kinetic.add (hz.integrable_coulomb mol)).sub
    (hz.integrable_sq.const_mul A)
  have h := hu.integral_inner_gradient hv
  rw [← integral_finsetSum _ (fun i _ => hk i), eq_neg_iff_add_eq_zero] at h
  rw [← sub_eq_zero]
  refine Eq.trans ?_ ((congrArg (fun z : ℝ => (-(1/2:ℝ)) * z) h).trans (mul_zero _))
  erw [energyForm, energyForm, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hz.integrable_kinetic.add (hz.integrable_coulomb mol))
      (hz.integrable_sq.const_mul A),
    ← integral_sub (hw.integrable_kinetic.add (hw.integrable_coulomb mol))
      (hw.integrable_sq.const_mul A),
    ← integral_sub h₂ h₁, ← integral_add hsum hl, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  have hp := congrArg (fun z : ℂ => ⟪z, w x + w x - u x⟫_ℝ) hx
  simp only [Molecule.shifted, Pi.zero_apply, inner_add_left, real_inner_smul_left,
    inner_zero_left, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq] at hp
  simp only [Pi.add_apply, Pi.sub_apply]
  simp only [norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq,
    fun i => real_inner_comm (dw i x) (du i x)]
  rw [real_inner_comm (w x) (u x)] at hp
  linarith

private lemma pair_integrable (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
    Integrable (fun x => ⟪u x, w x⟫_ℂ) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hw.toLp w)).congr ?_
  filter_upwards [hu.coeFn_toLp, hw.coeFn_toLp] with x h1 h2
  rw [h1, h2]

lemma pair_sub_proj {v : Config 3 → ℂ} (hv : MemLp v 2 volume)
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) (a : ℂ) :
    (∫ x, ⟪v x, w x - a • u x⟫_ℂ) = (∫ x, ⟪v x, w x⟫_ℂ) - a * ∫ x, ⟪v x, u x⟫_ℂ := by
  simp only [inner_sub_right, inner_smul_right]
  rw [integral_sub (pair_integrable hv hw) ((pair_integrable hv hu).const_mul a), integral_const_mul]

def complexMult (a : ℂ) : ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.lsmul ℂ ℂ) a).restrictScalars ℝ

lemma shifted_complexMult (he : mol.shifted A u l =ᵐ[volume] 0) (a : ℂ) :
    mol.shifted A (fun x => complexMult a (u x)) (fun x => complexMult a (l x)) =ᵐ[volume] 0 := by
  filter_upwards [he] with x hx
  simpa only [Molecule.shifted, Pi.zero_apply, map_add, map_smul, map_zero] using
    congrArg (complexMult a) hx

end MolecularGround.Fractional.Trimer

namespace MolecularGround.Fractional.EquilateralTrimer

open Trimer

variable {D A L : ℝ} (g : EquilateralTrimer D)

/-- A lower bound on the orthogonal complement of all six low modes
yields the alternating floor after only the five forbidden modes are removed. -/
def spatialFloorOfSix (u₀ u : Config 3 → ℂ) (s : Fin 4 → Config 3 → ℂ)
    (h₀ : MemLp u₀ 2 volume) (hs : ∀ i, MemLp (s i) 2 volume)
    (hsym : ∀ π, ∀ᵐ x, u₀ (permute π x) = u₀ x)
    (havg : ∀ i, ∀ᵐ x, s i x + s i (g.cycleConfig x) + s i (g.cycleConfig (g.cycleConfig x)) = 0)
    {du : Fin 3 × Fin 3 → Config 3 → ℂ} {l : Config 3 → ℂ}
    (hu : HasH2Laplacian u du l) (he : g.molecule.shifted A u l =ᵐ[volume] 0)
    (hn : (∫ x, ⟪u x, u x⟫_ℂ) = 1)
    (ho : (∫ x, ⟪u₀ x, u x⟫_ℂ) = 0)
    (ho' : ∀ i, (∫ x, ⟪s i x, u x⟫_ℂ) = 0)
    (hL : A ≤ L)
    (hgap : ∀ (w : Config 3 → ℂ) (dw : Fin 3 × Fin 3 → Config 3 → ℂ), HasH1Gradient w dw →
      (∫ x, ⟪u₀ x, w x⟫_ℂ) = 0 → (∀ i, (∫ x, ⟪s i x, w x⟫_ℂ) = 0) →
      (∫ x, ⟪u x, w x⟫_ℂ) = 0 → L * (∫ x, ‖w x‖ ^ 2) ≤ energyForm g.molecule w dw) :
    g.SpatialFloor A where
  trivial := u₀
  standard := s
  symmetric := hsym
  mem := hs
  average := havg
  lower w dw hw hw₀ hw' := by
    let a := ∫ x, ⟪u x, w x⟫_ℂ
    have h := hu.clm (complexMult a)
    have hz := hw.sub h.hasH1Gradient
    have hp := fun {v} (hv : MemLp v 2 volume) =>
      pair_sub_proj hv hu.hasH1Gradient.memLp hw.memLp a
    have hb := hgap _ _ hz
      ((hp h₀).trans (by rw [hw₀,ho,mul_zero,sub_self]))
      (fun i => (hp (hs i)).trans (by rw [hw' i,ho' i,mul_zero,sub_self]))
      ((hp hu.hasH1Gradient.memLp).trans (by rw [hn,mul_one]; exact sub_self _))
    rw [← sub_nonneg, ← shifted_energy_sub h (shifted_complexMult he a) hw]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hL
      (integral_nonneg (fun x => sq_nonneg _))).trans hb)

end MolecularGround.Fractional.EquilateralTrimer
