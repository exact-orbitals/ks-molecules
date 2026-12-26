module
public import MolecularGround.Analysis.ContinuumSheetInnerGlobal
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumSheetPoly_exp (κ r : ℝ) (hκ : 0 < κ) (hr : 0 ≤ r) :
    (1+r)^3 ≤ (max 1 (12/κ))^3*Real.exp (κ*r/4) := by
  let A := max 1 (12/κ)
  have hA : 1 ≤ A := le_max_left _ _
  have hA' : 12/κ ≤ A := le_max_right _ _
  have hκA : 12 ≤ A*κ := (div_le_iff₀ hκ).1 hA'
  have h : 1+r ≤ A*(1+κ*r/12) := by
    have hmul := mul_le_mul_of_nonneg_right hκA hr
    nlinarith only [hA,hmul]
  have hE : 1+κ*r/12 ≤ Real.exp (κ*r/12) := by linarith [Real.add_one_le_exp (κ*r/12)]
  have h' := h.trans (mul_le_mul_of_nonneg_left hE (by linarith))
  calc
    _ ≤ (A*Real.exp (κ*r/12))^3 := pow_le_pow_left₀ (by positivity) h' 3
    _ = _ := by rw [mul_pow,←Real.exp_nat_mul]; congr 2 <;> norm_num <;> ring

theorem continuumSheetGrowth_exp_envelope (K C D G κ : ℝ)
    (hK : 0 ≤ K) (hC : 0 < C) (hD : 0 ≤ D) (hG : 0 ≤ G) (hκ : 0 < κ) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 ≤ M ∧
      ∀ e r : ℝ,0 ≤ e → e ≤ ε → 0 ≤ r →
        continuumSheetGrowth K C D e G r ≤ M*Real.exp (κ*r/2) := by
  let a := 2*C*Real.pi
  have ha : 0 < a := by unfold a;positivity
  let ε := min 1 ((κ/(8*a))^2)
  have hε : 0 < ε := lt_min zero_lt_one (sq_pos_of_pos (div_pos hκ (by positivity)))
  let M := 16*C*Real.sqrt (2*K)*D*G*(max 1 (12/κ))^3*Real.exp (a+a^2/(4*(κ/8)))
  have hM : 0 ≤ M := by unfold M;positivity
  refine ⟨ε,M,hε,hM,?_⟩
  intro e r he heε hr
  let Z := 1+Real.sqrt r+Real.sqrt e*r
  have hZ : 0 ≤ Z := by unfold Z;positivity
  have he1 : e ≤ 1 := heε.trans (min_le_left _ _)
  have hsqe : Real.sqrt e ≤ 1 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by simpa using he1⟩
  have hsqe' : Real.sqrt e ≤ κ/(8*a) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,heε.trans (min_le_right _ _)⟩
  have hZb : Z ≤ 2*(1+r) := by
    have hsr : Real.sqrt r ≤ 1+r := (Real.sqrt_le_iff).2 ⟨by positivity,by nlinarith [sq_nonneg r]⟩
    unfold Z
    nlinarith [mul_le_mul_of_nonneg_right hsqe hr]
  have hR : Real.sqrt (2*K*r) ≤ Real.sqrt (2*K)*(1+r) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*K)]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).2 ⟨by positivity,by nlinarith [sq_nonneg r]⟩) (Real.sqrt_nonneg _)
  have hExpArg : a*Z ≤ a+a^2/(4*(κ/8))+κ*r/4 := by
    have hb : 0 < κ/8 := by positivity
    have hS : a*Real.sqrt r ≤ a^2/(4*(κ/8))+(κ/8)*r := by
      apply le_of_mul_le_mul_left _ (show 0 < 4*(κ/8) by positivity)
      rw [mul_add,mul_div_cancel₀ _ (by positivity : (4*(κ/8))≠0)]
      have h := sq_nonneg (2*(κ/8)*Real.sqrt r-a)
      rw [show (2*(κ/8)*Real.sqrt r-a)^2=(2*(κ/8))^2*r-4*(κ/8)*a*Real.sqrt r+a^2 by
        calc
          _ = (2*(κ/8))^2*(Real.sqrt r)^2-4*(κ/8)*a*Real.sqrt r+a^2 := by ring
          _ = _ := by rw [Real.sq_sqrt hr]] at h
      nlinarith only [h]
    have hE : a*Real.sqrt e≤κ/8 := by
      have h := mul_le_mul_of_nonneg_left hsqe' ha.le
      calc
        _ ≤ a*(κ/(8*a)) := h
        _ = _ := by field_simp
    unfold Z
    nlinarith only [hS,mul_le_mul_of_nonneg_right hE hr]
  have hPoly : Z^2*Real.sqrt (2*K*r) ≤ 4*Real.sqrt (2*K)*(1+r)^3 := by
    have hs := mul_le_mul (pow_le_pow_left₀ hZ hZb 2) hR (Real.sqrt_nonneg _) (by positivity)
    calc
      _ ≤ (2*(1+r))^2*(Real.sqrt (2*K)*(1+r)) := hs
      _ = _ := by ring
  have hExp := Real.exp_le_exp.mpr hExpArg
  have hP := continuumSheetPoly_exp κ r hκ hr
  unfold continuumSheetGrowth
  change 4*C*Z^2*Real.exp (a*Z)*Real.sqrt (2*K*r)*D*G≤_
  calc
    _ = (4*C*D*G)*(Z^2*Real.sqrt (2*K*r))*Real.exp (a*Z) := by ring
    _ ≤ (4*C*D*G)*(4*Real.sqrt (2*K)*(1+r)^3)*Real.exp (a+a^2/(4*(κ/8))+κ*r/4) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hPoly (by positivity)) hExp (Real.exp_nonneg _) (by positivity)
    _ ≤ (4*C*D*G)*(4*Real.sqrt (2*K)*((max 1 (12/κ))^3*Real.exp (κ*r/4)))*
          Real.exp (a+a^2/(4*(κ/8))+κ*r/4) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (by positivity)) (by positivity)) (Real.exp_nonneg _)
    _ = M*Real.exp (κ*r/2) := by
      unfold M
      have hE := Real.exp_add (κ*r/4) (κ*r/4)
      rw [show κ*r/4+κ*r/4=κ*r/2 by ring] at hE
      rw [hE,Real.exp_add (a+a^2/(4*(κ/8))) (κ*r/4)]
      ring

theorem continuumIntegrableExpNorm (b : ℝ) (hb : 0 < b) :
    Integrable (fun x : R3=>Real.exp (-b*‖x‖)) volume := by
  let C := 2+48/b^4
  have hC : 0 ≤ C := by unfold C;positivity
  have h := integrable_rpow_neg_one_add_norm_sq (E:=R3) (μ:=(volume:Measure R3)) (r:=4) (by norm_num [R3])
  have h' : Integrable (fun x : R3=>((1+‖x‖^2)^2)⁻¹) volume := by norm_num at h; exact h
  apply (h'.const_mul C).mono' (by fun_prop)
  filter_upwards with x
  let r := ‖x‖
  have hr : 0 ≤ r := norm_nonneg _
  have hE : 1 ≤ Real.exp (b*r) := Real.one_le_exp_iff.mpr (mul_nonneg hb.le hr)
  have hPow := Real.pow_div_factorial_le_exp (b*r) (mul_nonneg hb.le hr) 4
  norm_num at hPow
  have hPow' : r^4 ≤ 24/b^4*Real.exp (b*r) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < b^4 by positivity)).2
    rw [mul_pow] at hPow
    nlinarith only [hPow]
  have hPoly : (1+r^2)^2 ≤ C*Real.exp (b*r) := by
    have h₁ := sq_nonneg (r^2-1)
    calc
      _ ≤ 2+2*r^4 := by nlinarith only [h₁]
      _ ≤ 2*Real.exp (b*r)+2*(24/b^4*Real.exp (b*r)) := by linarith only [hE,hPow']
      _ = _ := by unfold C;ring
  change ‖Real.exp (-b*r)‖ ≤ C*((1+r^2)^2)⁻¹
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),show -b*r= -(b*r) by ring,Real.exp_neg]
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (show 0<(1+r^2)^2 by positivity)).2
  apply le_of_mul_le_mul_left _ (Real.exp_pos (b*r))
  calc
    _ = (1+r^2)^2 := by field_simp
    _ ≤ _ := by simpa [mul_comm] using hPoly

end MolecularGround
