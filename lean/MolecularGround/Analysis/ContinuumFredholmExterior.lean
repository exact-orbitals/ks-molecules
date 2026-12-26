module
public import MolecularGround.Analysis.ContinuumFredholmPhase
public import MolecularGround.Analysis.ContinuumWeightedForm
open MeasureTheory Set Filter
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumFredholmEnergyPhase (θ α ρ : ℝ) :
    let β := (2*θ+α-Real.pi)/2;
    -(Complex.exp (((-β:ℝ):ℂ)*Complex.I)*Complex.exp ((2*θ:ℂ)*Complex.I)*
      ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I))) =
      (ρ:ℂ)*Complex.exp ((β:ℂ)*Complex.I) := by
  intro β
  have he : Complex.exp ((-β:ℝ)*Complex.I)*Complex.exp ((2*θ:ℂ)*Complex.I)*
      Complex.exp ((α:ℂ)*Complex.I)=Complex.exp ((β:ℂ)*Complex.I)*Complex.exp ((Real.pi:ℂ)*Complex.I) := by
    rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
    congr 1
    unfold β
    push_cast
    ring
  rw [show Complex.exp (((-β:ℝ):ℂ)*Complex.I)*Complex.exp ((2*θ:ℂ)*Complex.I)*
      ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)) =
      (ρ:ℂ)*(Complex.exp (((-β:ℝ):ℂ)*Complex.I)*Complex.exp ((2*θ:ℂ)*Complex.I)*Complex.exp ((α:ℂ)*Complex.I)) by ring,he,Complex.exp_pi_mul_I]
  ring

theorem continuumFredholmExteriorLower (mol : Molecule) (r θ α ρ η c : ℝ)
    (dir : R3) (v : ContinuumJetIndex→ℂ)
    (hr : 0<r) (hdir : ∑ i : Fin 3,dir i^2=1)
    (hρ : 0<ρ) (hη : 0≤η) (hc : 0<c) (hc₁ : c≤1/2) (hc₂ : c≤Real.sin (2*η))
    (hβ : -Real.pi/2+2*η≤(2*θ+α-Real.pi)/2) (hβ' : (2*θ+α-Real.pi)/2≤0)
    (hU : ‖mol.continuumRadialPotential dir (continuumContourQ r θ)‖≤c*ρ/2) :
    let β := (2*θ+α-Real.pi)/2
    let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
    let V := v none
    let D := continuumWeightedReducedDerivative 1 r 0 dir v
    let a₂ := continuumWeightedAngularSq r 1 dir v
    (c/4)*‖D‖^2+c*(a₂/(2*r^2))+(c*ρ/2)*‖V‖^2≤
      (mol.continuumContourDensity r θ 0 dir E (continuumWeightedTestJet 1 θ β 0 0 0 dir v) v).re := by
  intro β E V D a₂
  obtain ⟨hRad,hAng⟩ := continuumInteriorKinetic_coefficients (T:=0) (β:=β) (τ:=0) le_rfl hη hc₁
    (by norm_num; linarith) hc₂
    (Or.inr ⟨rfl,hβ,hβ'⟩)
  have hA := continuumWeightedAngularSq_nonneg r 1 dir v hdir
  have hKin := continuumInteriorWeightedKinetic_lower (c:=c) (M:=0) (β:=β)
    (τ:=0) (θp:=0) (βp:=0) V D hc hr hA (by simp) hRad hAng
  norm_num at hKin
  let b := Complex.exp (((-β:ℝ):ℂ)*Complex.I)
  let p := Complex.exp ((2*θ:ℂ)*Complex.I)
  let U := mol.continuumRadialPotential dir (continuumContourQ r θ)
  have henergy : -(b*p*E)=(ρ:ℂ)*Complex.exp ((β:ℂ)*Complex.I) := continuumFredholmEnergyPhase θ α ρ
  have hmass : c*ρ≤(-(b*p*E)).re := by
    rw [henergy,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hb : c≤b.re := by simpa [b] using hAng
    have he : (Complex.exp ((β:ℂ)*Complex.I)).re=b.re := by
      unfold b
      simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg]
    rw [he]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hb hρ.le
  have hn : ‖b*p*U‖=‖U‖ := by
    rw [norm_mul,norm_mul]
    unfold b p
    simp [Complex.norm_exp,Complex.mul_re]
  have hup : -(c*ρ/2)≤(b*p*U).re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (b*p*U))).1
    rw [hn] at h
    change ‖U‖≤c*ρ/2 at hU
    linarith
  have hpot : c*ρ/2≤(b*p*(U-E)).re := by
    rw [mul_sub,Complex.sub_re]
    rw [Complex.neg_re] at hmass
    linarith
  have hpot' := mul_le_mul_of_nonneg_right hpot (sq_nonneg ‖V‖)
  rw [mol.continuumInteriorContourDensity_identity r θ 0 β 0 0 dir E v hr.ne' hdir]
  change _≤(continuumInteriorWeightedKinetic β 0 0 0 r a₂ V D + b*(1+Complex.I*(0:ℂ))*p*(U-E)*((‖V‖^2:ℝ):ℂ)).re
  simp only [mul_zero,add_zero,mul_one,Complex.add_re]
  rw [show (b*p*(U-E)*((‖V‖^2:ℝ):ℂ)).re=(b*p*(U-E)).re*‖V‖^2 by rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]]
  change c/4*‖D‖^2+c*(a₂/(2*r^2))≤(continuumInteriorWeightedKinetic β 0 0 0 r a₂ V D).re at hKin
  linarith only [hKin,hpot']

end MolecularGround
