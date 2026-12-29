module

public import MolecularGround.Fractional.TrimerMatchingVector
public import MolecularGround.Fractional.TrimerIonicEnergyError

/-! Physical ionic Hamiltonian applied to a normalized, spin-resolved vacancy trial. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace Laplacian ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicTrial

open AtomicProfile ReciprocalCrossing

variable {D K A : ℝ} (T : AtomicTrial (D/8) K) (g : EquilateralTrimer D)
  (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)

def ionicShift (g : EquilateralTrimer D) (E : ℝ) (f : Config 2 → SpinAmplitude) (y : Config 2) :=
  -(1/2:ℝ) • Δ f y + (g.molecule.coulombEnergy y - E) • f y

include hv in
lemma orderedShift (hd : 0 < D) (ht : Accurate T A) (a : Fin 3 × Bool) :
    ∃ e : TaggedSpace 2, (e =ᵐ[volume] ionicShift g (referenceEnergy D 2) (T.orderedSpin g v a)) ∧
      ‖e‖ ≤ √(residualConstant A 2)/D^2 := by
  have ha : Function.Injective (occupiedSites a) := fun i j h =>
    Fin.succ_injective _ ((siteOrder_bijective a).1 (show siteOrder a i.succ = siteOrder a j.succ by
      simpa [siteOrder] using h))
  obtain ⟨hm,hb⟩ := Accurate.product_residual g _ ht hd (Or.inl rfl) ha
  let f := g.molecule.shifted (referenceEnergy D 2)
    (T.ionProduct g (occupiedSites a)) (Δ (T.ionProduct g (occupiedSites a)))
  let L := ((ContinuousLinearMap.id ℂ ℂ).smulRight (v a)).restrictScalars ℝ
  have hf : MemLp f 2 volume := hm
  let h := L.comp_memLp' hf
  refine ⟨h.toLp _,?_,?_⟩
  · filter_upwards [h.coeFn_toLp] with y hy
    rw [hy,ionicShift,orderedSpin_lap]
    change L (f y) = _
    unfold f Molecule.shifted
    rw [map_add,map_smul,map_smul]
    rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [Lp.norm_toLp,toReal_eLpNorm_sq h,div_pow,← pow_mul]
  have he : (∫ y, ‖L (f y)‖^2) = ∫ y, ‖f y‖^2 := by
    simp [L,norm_smul,hv]
  have hl : residualConstant A 2 ≤ (√(residualConstant A 2))^2 := by
    rcases le_total 0 (residualConstant A 2) with h|h
    · exact (sq_sqrt h).ge
    exact h.trans (sq_nonneg _)
  exact he.le.trans (hb.trans (div_le_div_of_nonneg_right hl (by positivity)))

include hv in
lemma vacancyShift {E : ℝ} (hd : 0 < D) (ht : Accurate T A)
    (hE : |E-referenceEnergy D 2| ≤ 4*√(residualConstant A 2)/D^2) (i : Fin 3) :
    ∃ e : TaggedSpace 2, (e =ᵐ[volume] ionicShift g E (T.vacancySpin g v i)) ∧
      ‖e‖ ≤ 6*√(residualConstant A 2)/D^2 := by
  obtain ⟨u,hu,hU⟩ := T.orderedShift g v hv hd ht (i,false)
  obtain ⟨w,hw,hW⟩ := T.orderedShift g v hv hd ht (i,true)
  let a := (1/√2 : ℝ)
  let b := E-referenceEnergy D 2
  let z := T.vacancyFiber g v hv i
  refine ⟨a • (u-w) - b • z,?_,?_⟩
  · filter_upwards [hu,hw,Lp.coeFn_sub (a • (u-w)) (b • z),Lp.coeFn_smul a (u-w),
      Lp.coeFn_smul b z,Lp.coeFn_sub u w,T.vacancyFiber_coe g v hv i] with y h₁ h₂ h₃ h₄ h₅ h₆ h₇
    change z y = _ at h₇
    rw [h₃,Pi.sub_apply,h₄,h₅,Pi.smul_apply,Pi.smul_apply,h₆,Pi.sub_apply,h₁,h₂,h₇,
      ionicShift,ionicShift,ionicShift,vacancySpin_lap,vacancySpin]
    unfold a b
    module
  have hz : ‖z‖ = 1 := (T.vacancyFiber_orthonormal g v hv (by linarith)).1 _
  have ha : ‖a‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by unfold a;positivity)]
    exact (div_le_one (by positivity : 0 < √2)).2 (one_le_sqrt.mpr (by norm_num))
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,hz,mul_one,Real.norm_eq_abs b]
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ha).trans
    ((norm_sub_le _ _).trans (add_le_add hU hW))) hE).trans_eq (by ring)

end MolecularGround.Fractional.Trimer.AtomicTrial
