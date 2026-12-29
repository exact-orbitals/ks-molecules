module

public import MolecularGround.Fractional.TrimerExteriorIonicForm
public import MolecularGround.Fractional.TrimerTaggedSpectatorPairing
import all MolecularGround.Fractional.TrimerTaggedSpectatorPairing

/-! A fixed ionic form gap survives at least half its size on the
orthogonal tagged channel sufficiently far from the molecule. -/

open Filter MeasureTheory Set Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- Dropping the positive clipped repulsion in the equivalent tag bound
costs at most any prescribed positive fixed constant far out. -/
theorem eventually_tagEnergy_lower_constant {mol : Molecule} (hQ : totalCharge mol = 3)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ X : Config 1, R ≤ ‖pos X 0‖ →
      ∀ y : Config 2, -(δ/2) ≤ mol.tagEnergy X y := by
  let B := ∑ a, mol.charge a * ‖mol.position a‖
  let A := ∑ a, ‖mol.position a‖
  let R := max (max 1 (2*A)) (2*(3+2*B)/δ)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => mul_nonneg (mol.charge_pos _).le (norm_nonneg _)
  refine ⟨R,(le_max_left _ _).trans (le_max_left _ _),fun X hX y => ?_⟩
  let r := ‖pos X 0‖
  have h1 : 1 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hr : 0 < r := zero_lt_one.trans_le h1
  have hA : ∀ a, ‖mol.position a‖ ≤ r/2 := by
    intro a
    have h := Finset.single_le_sum (f := fun a => ‖mol.position a‖)
      (fun b _ => norm_nonneg _) (Finset.mem_univ a)
    have hA₂ : 2*A ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
    linarith only [h,hA₂]
  have hC : (3+2*B)/r ≤ δ/2 := by
    apply (div_le_iff₀ hr).mpr
    have h := (div_le_iff₀ hδ).mp ((le_max_right (max 1 (2*A)) _).trans hX)
    change 2*(3+2*B) ≤ r*δ at h
    nlinarith only [h]
  have hB' : 2*B/r^2 ≤ 2*B/r :=
    div_le_div_of_nonneg_left (by positivity) hr
      (by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr h1)])
  have hc := tagEnergy_lower_clipped hQ X hr hA y
  have hd := (spectatorDeficit_bounds X hr y).2.1
  change -1/r - 2*B/r^2 - spectatorDeficit X y ≤ _ at hc
  rw [neg_div] at hc
  rw [add_div] at hC
  change spectatorDeficit X y ≤ 2 / r at hd
  rw [show (3:ℝ)/r = 1/r + 2/r by ring] at hC
  linarith only [hc,hd,hB',hC]

/-- A scalar ground-orthogonal channel with gap δ retains the form
floor I + δ/2 for every tagged position outside the fixed sphere. -/
theorem eventually_orthogonalIonicForm {mol : Molecule} (hQ : totalCharge mol = 3)
    {Eion δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ X : Config 1, R ≤ ‖pos X 0‖ →
      ∀ {E : ℝ} {u : Config 2 → ℂ} {du : Fin 2 × Fin 3 → Config 2 → ℂ},
        HasH1Gradient u du →
        (Eion + δ) * (∫ y, ‖u y‖^2) ≤ energyForm mol u du →
        (Eion - E + δ/2) * (∫ y, ‖u y‖^2) ≤ energyForm mol u du +
          (∫ y, mol.tagEnergy X y * ‖u y‖^2) - E * (∫ y, ‖u y‖^2) := by
  obtain ⟨R,hR,hLower⟩ := eventually_tagEnergy_lower_constant hQ hδ
  refine ⟨R,hR,fun X hX {E u du} hu hF => ?_⟩
  have hT : Integrable (fun y => mol.tagEnergy X y * ‖u y‖^2) :=
    (integrable_inner_of_memLp (spectatorTag_memLp (mol := mol) X hu) hu.memLp).congr
      (.of_forall fun _ => by simp only [real_inner_smul_left,real_inner_self_eq_norm_sq])
  have hi := integral_mono (hu.integrable_sq.const_mul (-(δ/2))) hT fun y =>
    mul_le_mul_of_nonneg_right (hLower X hX y) (sq_nonneg _)
  rw [integral_const_mul] at hi
  nlinarith only [hi,hF]

end MolecularGround.Fractional.ReciprocalCrossing
