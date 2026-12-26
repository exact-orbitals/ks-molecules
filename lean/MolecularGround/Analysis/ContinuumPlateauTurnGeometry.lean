module
public import MolecularGround.Analysis.ContinuumPlateauRayBranch
open Set Metric
@[expose] public noncomputable section
namespace MolecularGround

theorem Molecule.continuumPlateau_turn_geometry (mol : Molecule) (y x : R3) (r α ε : ℝ)
    (hy : 0<‖y‖) (hr : 0<r) (hrY : r≤‖y‖/16) (hX : ‖x-y‖≤r/2)
    (hε : 0<ε) (hε4 : ε≤1/4) (hScale : ε*‖x‖≤r/4)
    (hN : ∀ a,2*(4*‖mol.position a‖+1)≤‖y‖) :
    0<‖x‖ ∧ (∀ a,4*‖mol.position a‖+1≤‖y‖) ∧
    (∀ z∈ball (1:ℂ) ε,‖z • continuumRealEmbed x-continuumRealEmbed y‖≤‖y‖/16) ∧
    (∀ z∈ball (1:ℂ) ε,∀ a,4*‖mol.position a‖+1≤‖z*((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))‖) ∧
    ∀ z∈ball (1:ℂ) ε,z • realEmbed x∈ball (realEmbed y) r := by
  have hxLower : (31/32:ℝ)*‖y‖≤‖x‖ := by
    have h := norm_add_le (y-x) x
    rw [sub_add_cancel,norm_sub_rev] at h
    linarith
  have hx : 0<‖x‖ := by linarith
  have hN' : ∀ a,4*‖mol.position a‖+1≤‖y‖ := by intro a; linarith [hN a,norm_nonneg (mol.position a)]
  have hG (z : ℂ) (hz : z∈ball (1:ℂ) ε) :
      ‖z • continuumRealEmbed x-continuumRealEmbed y‖<r := by
    have hz' : ‖z-1‖<ε := by simpa [mem_ball,dist_eq_norm] using hz
    have he : z • continuumRealEmbed x-continuumRealEmbed y=
      (z-1) • continuumRealEmbed x+(continuumRealEmbed x-continuumRealEmbed y) := by rw [sub_smul,one_smul];abel
    rw [he]
    have h := norm_add_le ((z-1) • continuumRealEmbed x) (continuumRealEmbed x-continuumRealEmbed y)
    rw [norm_smul,continuumRealEmbed_norm] at h
    have hreal : ‖continuumRealEmbed x-continuumRealEmbed y‖=‖x-y‖ := by
      change ‖realEmbed x-realEmbed y‖=_
      rw [←map_sub,LinearIsometry.norm_map]
    rw [hreal] at h
    have hmul := mul_le_mul_of_nonneg_right hz'.le (norm_nonneg x)
    linarith
  refine ⟨hx,hN',fun z hz=>(hG z hz).le.trans hrY,?_,?_⟩
  · intro z hz a
    have hz' : ‖z-1‖<ε := by simpa [mem_ball,dist_eq_norm] using hz
    have hzLow : (3/4:ℝ)≤‖z‖ := by
      have h := norm_add_le (1-z) z
      rw [sub_add_cancel,norm_one,norm_sub_rev] at h
      linarith
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.le]
    have hrot : ‖Complex.exp ((α:ℂ)*Complex.I)‖=1 := by simp [Complex.norm_exp,Complex.mul_re]
    rw [hrot,mul_one]
    have hprod := mul_le_mul hzLow hxLower (by positivity) (norm_nonneg z)
    nlinarith [hN a]
  · intro z hz
    rw [mem_ball,dist_eq_norm]
    exact hG z hz

end MolecularGround
