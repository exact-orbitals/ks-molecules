module
public import MolecularGround.Analysis.ContinuumAnnulusGeometry
open Set
@[expose] public noncomputable section
namespace MolecularGround

/-- Number of small turns needed for a prescribed lifted total angle. -/
def continuumTurnCount (c ε β : ℝ) : ℕ := ⌈16*|β|/(c*ε)⌉₊+1

theorem continuumTurnCount_bounds (c ε β : ℝ) (hc : 0<c) (hε : 0<ε) :
    let N := continuumTurnCount c ε β
    0<N ∧ 16*|β| < (N:ℝ)*(c*ε) ∧ (N:ℝ)*ε  ≤  16*|β|/c+2*ε := by
  intro N
  have hX : 0 ≤ 16*|β|/(c*ε) := by positivity
  have hCeil := Nat.le_ceil (16*|β|/(c*ε))
  have hCeil' := Nat.ceil_lt_add_one hX
  have hN : (N:ℝ)=(⌈16*|β|/(c*ε)⌉₊:ℝ)+1 := by simp [N,continuumTurnCount]
  refine ⟨by simp [N,continuumTurnCount],?_,?_⟩
  · have h := (div_lt_iff₀ (mul_pos hc hε)).1 (show 16*|β|/(c*ε)<(N:ℝ) by linarith)
    exact h
  · have h := mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ 16*|β|/(c*ε)+2 by linarith) hε.le
    have he : (16*|β|/(c*ε)+2)*ε=16*|β|/c+2*ε := by
      field_simp [hc.ne',hε.ne'] <;> ring
    rwa [he] at h

theorem continuumTurnCount_angle (c ε β : ℝ) (hc : 0<c) (hε : 0<ε)
    (hc16 : c ≤ 1/16) (hε16 : ε ≤ 1/16) :
    let N := continuumTurnCount c ε β
    let δ := β/(N:ℝ)
    0<N ∧ (N:ℝ)*δ=β ∧ |δ| ≤ 1 ∧ 8*|δ| < c*ε := by
  intro N δ
  obtain ⟨hN,hstep,_⟩ := continuumTurnCount_bounds c ε β hc hε
  have hNreal : 0<(N:ℝ) := by exact_mod_cast hN
  have hδ : 8*|δ|<c*ε := by
    unfold δ
    rw [abs_div,abs_of_pos hNreal,←mul_div_assoc]
    apply (div_lt_iff₀ hNreal).2
    nlinarith [abs_nonneg β]
  have hce : c*ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hc16 hε.le]
  refine ⟨hN,?_,by linarith,hδ⟩
  unfold δ
  field_simp [hNreal.ne']

theorem continuumAnnulus_shrink_bound (c ε β A : ℝ) (hc : 0<c) (hε : 0<ε)
    (hε16 : ε ≤ 1/16) (hβ : |β| ≤ A) :
    (1+2*ε)^(continuumTurnCount c ε β+2)  ≤  Real.exp (32*A/c+1) := by
  obtain ⟨hN,_,hNbound⟩ := continuumTurnCount_bounds c ε β hc hε
  have hbase : 1+2*ε ≤ Real.exp (2*ε) := by linarith [Real.add_one_le_exp (2*ε)]
  calc
    _  ≤  (Real.exp (2*ε))^(continuumTurnCount c ε β+2) := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((2*ε)*((continuumTurnCount c ε β+2:ℕ):ℝ)) := by rw [←Real.exp_nat_mul];congr 1;ring
    _  ≤  _ := by
      apply Real.exp_le_exp.mpr
      push_cast
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by norm_num : 0 ≤ (16:ℝ))) hc.le
      calc
        _ = 2*((continuumTurnCount c ε β:ℝ)*ε)+4*ε := by ring
        _ ≤ 2*(16*|β|/c+2*ε)+4*ε := by linarith [hNbound]
        _ ≤ 2*(16*A/c+2*ε)+4*ε := by linarith [h]
        _ ≤ 32*A/c+1 := by ring_nf;linarith

end MolecularGround
