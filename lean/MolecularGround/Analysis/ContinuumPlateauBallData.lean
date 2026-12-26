module
public import MolecularGround.Analysis.ContinuumPlateauStep
open MeasureTheory Set Filter Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumPlateau_coefficient_ball_bound (mol : Molecule)
    (y : R3) (s α : ℝ) (E : ℂ) (hs : 0<s) (hy : 0<‖y‖) (hsY : s≤‖y‖/16)
    (hN : ∀ a,4*‖mol.position a‖+1+s≤‖y‖)
    (hsmall : 2*(3*(∑ a, mol.charge a)/‖y‖+‖E‖)≤1/s^2) :
    ∀ x∈ball y s, ‖mol.continuumPlateauRealCoefficient α E x‖≤1/s^2 := by
  intro x hx
  have hdist : ‖continuumRealEmbed x-continuumRealEmbed y‖≤‖y‖/16 := by
    have hh := realEmbed_dist x y
    change dist (continuumRealEmbed x) (continuumRealEmbed y)=dist x y at hh
    rw [dist_eq_norm] at hh
    rw [hh]
    exact (lt_of_lt_of_le (by simpa [mem_ball] using hx) hsY).le
  have hR (a) : 4*‖mol.position a‖+1≤‖x‖ := by
    have hd : ‖y-x‖<s := by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hx
    have h := norm_add_le (y-x) x
    rw [sub_add_cancel] at h
    linarith [hN a]
  have hR₀ (a) : 4*‖mol.position a‖+1≤‖y‖ := by linarith [hN a]
  have h := mol.continuumPlateauCoefficient_bound y α E (continuumRealEmbed x) hR₀ hdist
  rw [mol.continuumPlateauCoefficient_real y x α E hy hR] at h
  exact h.trans hsmall

theorem Molecule.continuumPlateau_ball_data (mol : Molecule) (Ω : Set R3)
    (u : R3→ℂ) (y : R3) (s α : ℝ) (E : ℂ) (hs : 0<s) (hy : 0<‖y‖)
    (hsY : s≤‖y‖/16) (hN : ∀ a,4*‖mol.position a‖+1+s≤‖y‖)
    (hsmall : 2*(3*(∑ a, mol.charge a)/‖y‖+‖E‖)≤1/s^2)
    (hsub : ball y s⊆Ω) (hu : MemLp u 2 (volume.restrict (ball y s)))
    (hw : HasWeakLaplacianIn Ω u (fun x=>mol.continuumPlateauRealCoefficient α E x*u x)) :
    let l := fun x=>mol.continuumPlateauRealCoefficient α E x*u x
    MemLp u 2 (volume.restrict (ball y s)) ∧ MemLp l 2 (volume.restrict (ball y s)) ∧
      EqOn l (fun x=>mol.continuumPlateauRealCoefficient α E x*u x) (ball y s) ∧
      HasWeakLaplacianIn (ball y s) u l := by
  let l := fun x=>mol.continuumPlateauRealCoefficient α E x*u x
  have hBound := mol.continuumPlateau_coefficient_ball_bound y s α E hs hy hsY hN hsmall
  have hl : MemLp l 2 (volume.restrict (ball y s)) := by
    apply hu.of_le_mul (c:=1/s^2) ((mol.continuumPlateauRealCoefficient_measurable α E).aestronglyMeasurable.mul hu.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    change ‖mol.continuumPlateauRealCoefficient α E x*u x‖≤_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hBound x hx) (norm_nonneg _)
  exact ⟨hu,hl,fun _ _=>rfl,fun η hη hηs=>hw η hη (hηs.trans hsub)⟩

end MolecularGround
