module
public import MolecularGround.Analysis.ContinuumEdgePairIntegral
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumEdgePoly_exp (n : ℕ) (c t : ℝ) (hc : 0<c) (ht : 0≤t) (hn : 0<n) :
    (1+t)^n≤(max 1 ((n:ℝ)/c))^n*Real.exp (c*t) := by
  let A := max 1 ((n:ℝ)/c)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hA : 1≤A := le_max_left _ _
  have hA' : (n:ℝ)/c≤A := le_max_right _ _
  have hN : (n:ℝ)≤A*c := (div_le_iff₀ hc).1 hA'
  have h : 1+t≤A*(1+c*t/n) := by
    apply le_of_mul_le_mul_right _ hn'
    calc
      _ ≤ (n:ℝ)*A+(A*c)*t := by nlinarith [mul_le_mul_of_nonneg_right hN ht,mul_le_mul_of_nonneg_left hA hn'.le]
      _ = _ := by field_simp
  have hE : 1+c*t/n≤Real.exp (c*t/n) := by linarith [Real.add_one_le_exp (c*t/n)]
  calc
    _ ≤ (A*Real.exp (c*t/n))^n := pow_le_pow_left₀ (by positivity) (h.trans (mul_le_mul_of_nonneg_left hE (by linarith))) n
    _ = _ := by rw [mul_pow,←Real.exp_nat_mul];congr 2;field_simp

theorem continuumEdgeSqrtPhase (S : ℝ) (hS : 0≤S) :
    Real.sqrt S/2 ≤ Real.sqrt (S/2) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [div_pow,Real.sq_sqrt hS,Real.sq_sqrt (by positivity)]
  linarith

theorem continuumEdgeMid_exp (a B C H : ℝ) (ha : 0<a) (_hB : 0≤B) (hC : 0<C) (hH : 0≤H) :
    ∃ M : ℝ,0≤M ∧ ∀ e S α : ℝ,0≤e → 0≤S → e*S≤B → 0≤α → α≤Real.pi →
      let T := Real.sqrt S
      let D := 1+Real.sqrt T+Real.sqrt e*T
      C*D^2*Real.exp (C*α*D)*(H*(1+S)^2*Real.exp (-a*Real.sqrt (S/2)/2)) ≤
        M*Real.exp (-a*T/16) := by
  let b := C*Real.pi
  let A := 2+Real.sqrt B
  let M := C*A^2*H*(max 1 (6/(a/16)))^6*Real.exp (b*(1+Real.sqrt B)+b^2/(4*(a/16)))
  have hb : 0<b := by unfold b;positivity
  refine ⟨M,by unfold M A b;positivity,?_⟩
  intro e S α he hS heS hα hαπ T D
  have hT : 0≤T := Real.sqrt_nonneg _
  have hT2 : T^2=S := Real.sq_sqrt hS
  have hRoot : Real.sqrt e*T≤Real.sqrt B := by
    rw [show T=Real.sqrt S from rfl,←Real.sqrt_mul he]
    exact Real.sqrt_le_sqrt heS
  have hD : 0≤D := by unfold D;positivity
  have hD' : D≤A*(1+T) := by
    have hs : Real.sqrt T≤1+T := (Real.sqrt_le_iff).2 ⟨by positivity,by nlinarith [sq_nonneg T]⟩
    unfold D A
    nlinarith [mul_nonneg (Real.sqrt_nonneg B) hT]
  have hPoly : D^2*(1+S)^2≤A^2*(1+T)^6 := by
    have hS' : 1+S≤(1+T)^2 := by nlinarith
    have hh := mul_le_mul (pow_le_pow_left₀ hD hD' 2) (pow_le_pow_left₀ (by positivity : 0≤1+S) hS' 2)
      (sq_nonneg _) (sq_nonneg _)
    exact hh.trans_eq (by ring)
  have hQuad : b*Real.sqrt T≤b^2/(4*(a/16))+(a/16)*T := by
    apply le_of_mul_le_mul_left _ (show 0<4*(a/16) by positivity)
    rw [mul_add,mul_div_cancel₀ _ (by positivity : (4*(a/16))≠0)]
    have h := sq_nonneg (2*(a/16)*Real.sqrt T-b)
    rw [show (2*(a/16)*Real.sqrt T-b)^2=(2*(a/16))^2*T-4*(a/16)*b*Real.sqrt T+b^2 by
      calc
        _ = (2*(a/16))^2*(Real.sqrt T)^2-4*(a/16)*b*Real.sqrt T+b^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hT]] at h
    nlinarith only [h]
  have hExpArg : C*α*D-a*Real.sqrt (S/2)/2 ≤
      b*(1+Real.sqrt B)+b^2/(4*(a/16))-(3*a/16)*T := by
    have hα' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαπ hC.le) hD
    have hSqrt := mul_le_mul_of_nonneg_left (continuumEdgeSqrtPhase S hS) ha.le
    change a*(T/2)≤a*Real.sqrt (S/2) at hSqrt
    have hbD := mul_le_mul_of_nonneg_left hRoot hb.le
    unfold b at *
    unfold D at hα'
    nlinarith only [hα',hSqrt,hbD,hQuad]
  have hExp := Real.exp_le_exp.mpr hExpArg
  have hP := continuumEdgePoly_exp 6 (a/16) T (by positivity) hT (by norm_num)
  calc
    _ = C*H*(D^2*(1+S)^2)*Real.exp (C*α*D-a*Real.sqrt (S/2)/2) := by rw [show C*α*D-a*Real.sqrt (S/2)/2=C*α*D+(-a*Real.sqrt (S/2)/2) by ring,Real.exp_add];ring
    _ ≤ C*H*(A^2*(1+T)^6)*Real.exp (b*(1+Real.sqrt B)+b^2/(4*(a/16))-(3*a/16)*T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPoly (by positivity)) hExp (Real.exp_nonneg _) (by positivity)
    _ ≤ C*H*(A^2*((max 1 (6/(a/16)))^6*Real.exp ((a/16)*T)))*
        Real.exp (b*(1+Real.sqrt B)+b^2/(4*(a/16))-(3*a/16)*T) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hP) (sq_nonneg _)) (by positivity)) (Real.exp_nonneg _)
    _ ≤ M*Real.exp (-a*T/16) := by
      have hE : Real.exp (a/16*T)*Real.exp (b*(1+Real.sqrt B)+b^2/(4*(a/16))-(3*a/16)*T) =
          Real.exp (b*(1+Real.sqrt B)+b^2/(4*(a/16)))*Real.exp (-a*T/8) := by rw [←Real.exp_add,←Real.exp_add];congr 1;ring
      calc
        _ = (C*H*A^2*(max 1 (6/(a/16)))^6)*(Real.exp (a/16*T)*Real.exp (b*(1+Real.sqrt B)+b^2/(4*(a/16))-(3*a/16)*T)) := by ring
        _ = M*Real.exp (-a*T/8) := by rw [hE];unfold M;ring
        _ ≤ M*Real.exp (-a*T/16) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha.le hT])) (by unfold M A b;positivity)
end MolecularGround
