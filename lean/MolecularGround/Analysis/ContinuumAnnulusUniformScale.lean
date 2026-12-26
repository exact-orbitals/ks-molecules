module
public import MolecularGround.Analysis.ContinuumAnnulusParameters
open Set
@[expose] public noncomputable section
namespace MolecularGround

def continuumAnnulusEpsilon (hi Z Eabs : ℝ) : ℝ :=
  1/(16*Real.sqrt (1+6*Z*hi+2*Eabs*hi^2))

/-- Uniform logarithmic elliptic scale throughout an annulus of upper
radius hi. Unlike a fixed Cartesian radius, this permits the prescribed
number of turns with a fixed logarithmic loss. -/
theorem continuumAnnulusEpsilon_bounds (hi Z Eabs : ℝ)
    (hhi : 0<hi) (hZ : 0 ≤ Z) (hE : 0 ≤ Eabs) :
    let ε := continuumAnnulusEpsilon hi Z Eabs
    0<ε ∧ ε ≤ 1/16 ∧
      ∀ r : ℝ, 0<r → r ≤ hi → 2*(3*Z/r+Eabs) ≤ 1/(ε*r)^2 := by
  intro ε
  let A := 1+6*Z*hi+2*Eabs*hi^2
  have hA : 1 ≤ A := by unfold A; nlinarith [mul_nonneg hZ hhi.le,mul_nonneg hE (sq_nonneg hi)]
  have hAp : 0<A := by linarith
  have hs : 0<Real.sqrt A := Real.sqrt_pos.2 hAp
  have hs2 := Real.sq_sqrt hAp.le
  have hs1 : 1 ≤ Real.sqrt A := by nlinarith
  have he : ε=1/(16*Real.sqrt A) := rfl
  have hε : 0<ε := by rw [he];positivity
  refine ⟨hε,?_,?_⟩
  · rw [he]
    apply (div_le_iff₀ (by positivity : 0<16*Real.sqrt A)).2
    linarith
  · intro r hr hrhi
    have hleft : 2*(3*Z/r+Eabs)*r^2=6*Z*r+2*Eabs*r^2 := by field_simp;ring
    have hden : (ε*r)^2=r^2/(256*A) := by
      rw [he,div_mul_eq_mul_div,div_pow,mul_pow,mul_pow,hs2];norm_num
    rw [hden,one_div_div]
    apply (le_div_iff₀ (sq_pos_of_pos hr)).2
    rw [hleft]
    have h1 := mul_le_mul_of_nonneg_left hrhi (show 0 ≤ 6*Z by positivity)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrhi 2) (show 0 ≤ 2*Eabs by positivity)
    unfold A
    nlinarith

theorem continuumAnnulusEpsilon_inv_bound (K Z Eabs ρ : ℝ)
    (hK : 0<K) (hZ : 0 ≤ Z) (hE : 0 ≤ Eabs) (hρ : 0<ρ) :
    (continuumAnnulusEpsilon (K*ρ) Z Eabs)⁻¹  ≤ 
      16*Real.sqrt (1+6*Z*K+2*K^2)*(1+Real.sqrt ρ+Real.sqrt Eabs*ρ) := by
  let C := 1+6*Z*K+2*K^2
  let A := 1+6*Z*(K*ρ)+2*Eabs*(K*ρ)^2
  let M := 1+ρ+Eabs*ρ^2
  have hC : 0<C := by unfold C;positivity
  have hM : 0<M := by unfold M;positivity
  have hA : 0<A := by unfold A;positivity
  have hAC : A ≤ C*M := by
    apply sub_nonneg.mp
    unfold A C M
    ring_nf
    positivity
  have hs := Real.sqrt_le_sqrt hAC
  rw [Real.sqrt_mul hC.le] at hs
  have hM' : Real.sqrt M ≤ 1+Real.sqrt ρ+Real.sqrt Eabs*ρ := by
    have h1 := Real.sq_sqrt hρ.le
    have h2 := Real.sq_sqrt hE
    have h3 := Real.sq_sqrt hM.le
    have hh : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg _
    have hh' : 0 ≤ Real.sqrt Eabs*ρ := by positivity
    unfold M at h3
    nlinarith [mul_nonneg hh hh',mul_nonneg (Real.sqrt_nonneg Eabs) hρ.le]
  unfold continuumAnnulusEpsilon
  rw [one_div,inv_inv]
  change 16*Real.sqrt A  ≤  16*Real.sqrt C*(1+Real.sqrt ρ+Real.sqrt Eabs*ρ)
  have h := hs.trans (mul_le_mul_of_nonneg_left hM' (Real.sqrt_nonneg C))
  linarith

end MolecularGround
