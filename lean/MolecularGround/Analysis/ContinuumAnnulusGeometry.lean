module
public import MolecularGround.Analysis.ContinuumPlateauTurnGeometry
open Set Metric
@[expose] public noncomputable section
namespace MolecularGround

def continuumAnnulus (lo hi : ℝ) : Set R3 := {x | lo<‖x‖ ∧ ‖x‖<hi}

theorem continuumAnnulus_open (lo hi : ℝ) : IsOpen (continuumAnnulus lo hi) := by
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem continuumAnnulus_ball_subset (lo hi ε : ℝ) (hlo : 0<lo) (hhi : 0<hi)
    (hε : 0<ε) (hε4 : ε ≤ 1/4)
    (y : R3) (hy : y∈continuumAnnulus (lo*(1+2*ε)) (hi/(1+2*ε))) :
    ball y (ε*‖y‖)⊆continuumAnnulus lo hi := by
  intro x hx
  have hy' : lo*(1+2*ε)<‖y‖ ∧ ‖y‖<hi/(1+2*ε) := hy
  have hq : 0<1+2*ε := by positivity
  have hqx : 0<1-ε := by linarith
  have hn : 0<‖y‖ := (mul_pos hlo hq).trans hy'.1
  have hd : ‖x-y‖<ε*‖y‖ := by simpa [mem_ball,dist_eq_norm] using hx
  have hL : (1-ε)*‖y‖<‖x‖ := by
    have h := norm_add_le (y-x) x
    rw [sub_add_cancel,norm_sub_rev] at h
    linarith
  have hU : ‖x‖<(1+ε)*‖y‖ := by
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    linarith
  refine ⟨?_,?_⟩
  · have h := mul_lt_mul_of_pos_left hy'.1 hqx
    have hqprod : 1≤(1-ε)*(1+2*ε) := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr (show 2*ε≤1 by linarith))]
    have hl := mul_le_mul_of_nonneg_right hqprod hlo.le
    nlinarith
  · have h := (lt_div_iff₀ hq).1 hy'.2
    have hh : (1+ε)*‖y‖≤(1+2*ε)*‖y‖ := mul_le_mul_of_nonneg_right (by linarith) hn.le
    nlinarith

def continuumAnnulusAt (lo hi ε : ℝ) (n : ℕ) : Set R3 :=
  continuumAnnulus (lo*(1+2*ε)^n) (hi/(1+2*ε)^n)

theorem continuumAnnulusAt_ball_subset (lo hi ε : ℝ) (hlo : 0<lo) (hhi : 0<hi)
    (hε : 0<ε) (hε4 : ε ≤ 1/4) (n : ℕ) (y : R3) (hy : y∈continuumAnnulusAt lo hi ε (n+1)) :
    ball y (ε*‖y‖)⊆continuumAnnulusAt lo hi ε n := by
  have hq : 0<1+2*ε := by positivity
  unfold continuumAnnulusAt at hy ⊢
  rw [pow_succ,←mul_assoc,←div_div] at hy
  exact continuumAnnulus_ball_subset _ _ ε (mul_pos hlo (pow_pos hq n)) (div_pos hhi (pow_pos hq n)) hε hε4 y hy

theorem continuumAnnulusAt_subset (lo hi ε : ℝ) (hlo : 0<lo) (hhi : 0<hi)
    (hε : 0<ε) {i j : ℕ} (hij : i≤j) :
    continuumAnnulusAt lo hi ε j⊆continuumAnnulusAt lo hi ε i := by
  intro x hx
  have hq : 1≤1+2*ε := by linarith
  have hpow : (1+2*ε)^i≤(1+2*ε)^j := pow_le_pow_right₀ hq hij
  have hh : lo*(1+2*ε)^j<‖x‖ ∧ ‖x‖<hi/(1+2*ε)^j := hx
  exact ⟨(mul_le_mul_of_nonneg_left hpow hlo.le).trans_lt hh.1,
    hh.2.trans_le (div_le_div_of_nonneg_left hhi.le (pow_pos (by linarith) _) hpow)⟩

end MolecularGround
