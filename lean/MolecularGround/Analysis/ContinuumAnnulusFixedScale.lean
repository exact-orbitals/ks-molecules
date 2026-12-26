module
public import MolecularGround.Analysis.ContinuumAnnulusUniformScale
open Set
@[expose] public noncomputable section
namespace MolecularGround

def continuumPlateauWidth (c : ℝ) : ℝ := 4*Real.exp (32*Real.pi/c+1)

theorem continuumPlateauWidth_gt_one (c : ℝ) (hc : 0<c) : 1<continuumPlateauWidth c := by
  unfold continuumPlateauWidth
  have h : 1 ≤ Real.exp (32*Real.pi/c+1) := Real.one_le_exp_iff.mpr (by positivity)
  linarith

/-- A fixed annular logarithmic width suffices for all energies and all
turns of magnitude at most pi. -/
theorem continuumAnnulus_fixed_geometry (c ε β ρ : ℝ)
    (hc : 0<c) (hε : 0<ε) (hε16 : ε ≤ 1/16) (hβ : |β| ≤ Real.pi) (hρ : 0<ρ) :
    let K := continuumPlateauWidth c
    let lo := ρ/K
    let hi := K*ρ
    let N := continuumTurnCount c ε β
    continuumAnnulus (ρ/2) (2*ρ) ⊆ continuumAnnulusAt (lo*(1+2*ε)) (hi/(1+2*ε)) ε (N+1) := by
  intro K lo hi N x hx
  have hK : 0<K := (zero_lt_one.trans (continuumPlateauWidth_gt_one c hc))
  have hq : 0<1+2*ε := by positivity
  have hPow : (1+2*ε)^(N+2) ≤ K/4 := by
    have h := continuumAnnulus_shrink_bound c ε β Real.pi hc hε hε16 hβ
    unfold K continuumPlateauWidth
    linarith
  have hLower : lo*(1+2*ε)^(N+2) ≤ ρ/4 := by
    have h := mul_le_mul_of_nonneg_left hPow (show 0 ≤ lo by unfold lo;positivity)
    unfold lo at h
    have he : ρ/K*(K/4)=ρ/4 := by field_simp [hK.ne']
    rwa [he] at h
  have hUpper : 4*ρ ≤ hi/(1+2*ε)^(N+2) := by
    apply (le_div_iff₀ (pow_pos hq _)).2
    have h := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 4*ρ by positivity)
    unfold hi
    linarith
  have hx' : ρ/2<‖x‖ ∧ ‖x‖<2*ρ := hx
  change lo*(1+2*ε)*(1+2*ε)^(N+1)<‖x‖ ∧
    ‖x‖<hi/(1+2*ε)/(1+2*ε)^(N+1)
  have heL : lo*(1+2*ε)*(1+2*ε)^(N+1)=lo*(1+2*ε)^(N+2) := by rw [pow_succ];ring
  have heU : hi/(1+2*ε)/(1+2*ε)^(N+1)=hi/(1+2*ε)^(N+2) := by
    rw [div_div,pow_succ]
    congr 1
    ring
  rw [heL,heU]
  exact ⟨hLower.trans_lt (by linarith),hx'.2.trans_le (by linarith)⟩

end MolecularGround
