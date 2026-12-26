module
public import MolecularGround.Analysis.ContinuumAnnulusUniformScale
@[expose] public noncomputable section
namespace MolecularGround

/-- The number of turns retains its linear dependence on the turning angle,
important for positive-energy continuation against any fixed exponential
weight. -/
theorem continuumAnnulus_turn_growth (c ε β D : ℝ) (hc : 0<c) (hε : 0<ε) (hD : 1 ≤ D) :
    D^(continuumTurnCount c ε β+1) ≤ D^3*Real.exp ((16*Real.log D/c)*|β|/ε) := by
  obtain ⟨_,_,hNbound⟩ := continuumTurnCount_bounds c ε β hc hε
  have hDp : 0<D := by linarith
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD
  have hN : (continuumTurnCount c ε β:ℝ) ≤ 16*|β|/(c*ε)+2 := by
    have hh := (le_div_iff₀ hε).2 hNbound
    have he : (16*|β|/c+2*ε)/ε=16*|β|/(c*ε)+2 := by field_simp [hc.ne',hε.ne'] <;> ring
    rwa [he] at hh
  have hE : ((continuumTurnCount c ε β+1:ℕ):ℝ)*Real.log D ≤ 
      3*Real.log D+(16*Real.log D/c)*|β|/ε := by
    push_cast
    have hh := mul_le_mul_of_nonneg_right hN hlog
    calc
      _  ≤  (16*|β|/(c*ε)+3)*Real.log D := by linarith
      _ = _ := by field_simp [hc.ne',hε.ne'] <;> ring
  calc
    _ = Real.exp (((continuumTurnCount c ε β+1:ℕ):ℝ)*Real.log D) := by
      rw [Real.exp_nat_mul,Real.exp_log hDp]
    _  ≤  Real.exp (3*Real.log D+(16*Real.log D/c)*|β|/ε) := Real.exp_le_exp.mpr hE
    _ = _ := by rw [Real.exp_add,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hDp]

/-- The initial Cartesian L²-to-sup loss is only a polynomial in the inverse
elliptic length scale. -/
theorem continuumAnnulus_initial_loss (lo ε : ℝ) (hlo : 1 ≤ lo) (hε : 0<ε) (hε1 : ε ≤ 1) :
    (ε*lo)^(-(3:ℝ)/2) ≤ (ε⁻¹)^2 := by
  have h := Real.rpow_le_rpow_of_nonpos hε (le_mul_of_one_le_right hε.le hlo) (by norm_num : -(3:ℝ)/2 ≤ 0)
  refine h.trans ?_
  rw [show -(3:ℝ)/2=-(3/2:ℝ) by ring,Real.rpow_neg hε.le,←Real.inv_rpow hε.le]
  have hi : 1 ≤ ε⁻¹ := by simpa [one_div] using (show (1:ℝ)≤1/ε from (le_div_iff₀ hε).2 (by simpa using hε1))
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hi (by norm_num)

end MolecularGround
