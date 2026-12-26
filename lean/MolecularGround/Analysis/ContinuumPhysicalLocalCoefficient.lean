module

public import MolecularGround.Analysis.ContinuumPhysicalLocalCoulomb
public import MolecularGround.Analysis.QuantitativeAnalyticRegularity

open Set Metric

@[expose] public noncomputable section
namespace MolecularGround

/-- At every non-nuclear point there is a complex ball where the physical
one-body differential equation has a bounded holomorphic coefficient. -/
theorem Molecule.continuumPhysicalLocalCoefficient (mol : Molecule) (b : ℝ) (z₀ : R3)
    (hz₀ : z₀∉range mol.position) :
    ∃ s>0,∃ W : ContinuumComplexR3 → ℂ,
      AnalyticOnNhd ℂ W (ball (continuumRealEmbed z₀) s) ∧
      (∀ z∈ball (continuumRealEmbed z₀) s,‖W z‖≤1/s^2) ∧
      ∀ x∈ball z₀ s,W (continuumRealEmbed x)=(-2*(mol.potential x+b):ℝ) := by
  let W : ContinuumComplexR3 → ℂ := fun z => -2*((∑ a,(mol.charge a:ℂ)*continuumLocalCoulombInverse (mol.position a) z₀ z)+(b:ℂ))
  have hO : IsOpen (range mol.position)ᶜ := (Set.finite_range _).isClosed.isOpen_compl
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hO z₀ hz₀
  have hD (a : Fin mol.numNuclei) : δ≤‖z₀-mol.position a‖ := by
    by_contra! h
    have hp : mol.position a∈ball z₀ δ := by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using h
    exact (hball hp) ⟨a,rfl⟩
  let M := 2*((∑ a,mol.charge a*(3/‖z₀-mol.position a‖))+|b|)
  have hM : 0≤M := by
    unfold M
    have hS : 0≤∑ a,mol.charge a*(3/‖z₀-mol.position a‖) := Finset.sum_nonneg fun a _ => by
      have h := (mol.charge_pos a).le
      positivity
    positivity
  let s := min (δ/16) (1/(M+1))
  have hs : 0<s := lt_min (by positivity) (by positivity)
  have hsδ : s≤δ/16 := min_le_left _ _
  have hsM : s≤1/(M+1) := min_le_right _ _
  have hs1 : s≤1 := hsM.trans ((div_le_one (by positivity : 0<M+1)).2 (by linarith))
  have hsmall : M≤1/s^2 := by
    have ht : s*(M+1)≤1 := (le_div_iff₀ (by positivity : 0<M+1)).1 hsM
    have hM2 : s^2*M ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hs1 (show 0 ≤ s*M by positivity)]
    exact (le_div_iff₀ (sq_pos_of_pos hs)).2 (by linarith)
  refine ⟨s,hs,W,?_,?_,?_⟩
  · intro z hz
    have hz' : ‖z-continuumRealEmbed z₀‖<s := by simpa [mem_ball,dist_eq_norm] using hz
    have h (a : Fin mol.numNuclei) : AnalyticAt ℂ (continuumLocalCoulombInverse (mol.position a) z₀) z :=
      continuumLocalCoulombInverse_analyticAt _ _ (fun he => hz₀ ⟨a,he.symm⟩) _
        (hz'.le.trans (hsδ.trans (by linarith [hD a])))
    have hSum (S : Finset (Fin mol.numNuclei)) : AnalyticAt ℂ (fun w => ∑ a ∈ S,(mol.charge a:ℂ)*continuumLocalCoulombInverse (mol.position a) z₀ w) z := by
      classical
      induction S using Finset.induction_on with
      | empty => simp; exact analyticAt_const
      | @insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact (analyticAt_const.fun_mul (h i)).fun_add ih
    unfold W
    exact analyticAt_const.fun_mul ((hSum Finset.univ).fun_add analyticAt_const)
  · intro z hz
    have hz' : ‖z-continuumRealEmbed z₀‖<s := by simpa [mem_ball,dist_eq_norm] using hz
    have hN (a : Fin mol.numNuclei) : ‖continuumLocalCoulombInverse (mol.position a) z₀ z‖≤3/‖z₀-mol.position a‖ :=
      continuumLocalCoulombInverse_bound _ _ (fun he => hz₀ ⟨a,he.symm⟩) _ (hz'.le.trans (hsδ.trans (by linarith [hD a])))
    have hn : ‖∑ a,(mol.charge a:ℂ)*continuumLocalCoulombInverse (mol.position a) z₀ z‖≤∑ a,mol.charge a*(3/‖z₀-mol.position a‖) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mol.charge_pos a).le]
      exact mul_le_mul_of_nonneg_left (hN a) (mol.charge_pos a).le
    unfold W
    rw [norm_mul,norm_neg,show ‖(2:ℂ)‖=2 by norm_num]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left hn |b|) (show (0:ℝ)≤2 by norm_num)).trans hsmall
  · intro x hx
    have hxδ : x∈ball z₀ δ := ball_subset_ball (hsδ.trans (by linarith)) hx
    have hN (a : Fin mol.numNuclei) : x≠mol.position a := by
      intro h
      exact (hball hxδ) ⟨a,h.symm⟩
    unfold W Molecule.potential
    push_cast
    congr 2
    apply Finset.sum_congr rfl
    intro a _
    rw [continuumLocalCoulombInverse_real _ _ _ (fun h => hz₀ ⟨a,h.symm⟩) (hN a),dist_eq_norm]
    push_cast
    ring

end MolecularGround
