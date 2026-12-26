module

public import MolecularGround.Analysis.ContinuumInteriorDensityIdentity
public import MolecularGround.Analysis.ContinuumWeightedExteriorIntegral

open MeasureTheory Filter Set
open scoped ContDiff

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def continuumInteriorKineticLower (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (c : ℝ) (v : H) (x : R3) : ℝ :=
  let r := ‖x‖
  let dir := continuumDirection x
  let jet := fun i => J i v x
  let D := continuumWeightedReducedDerivative 1 r 0 dir jet
  (c/4)*‖D‖^2+c*(continuumWeightedAngularSq r 1 dir jet/(2*r^2))

theorem continuumWeightedPhysicalDensity_inner_lower
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule)
    (θ τ μ β : ℝ→ℝ) (E : ℂ) (R η c M C T : ℝ) (v : H) (x : R3)
    (hx : x≠0) (hc : 0<c) (hη : 0≤η) (hc₁ : c≤1/2) (hc₂ : c≤Real.sin (2*η)) (hT : 0≤T) (hcT : c≤1/(1+T^2))
    (hμ : μ ‖x‖=0) (hμ' : deriv μ ‖x‖=0) (hM : |deriv θ ‖x‖|+|deriv β ‖x‖|≤M)
    (hProfile : (β ‖x‖=0 ∧ |τ ‖x‖|≤T) ∨
      (τ ‖x‖=0 ∧ -Real.pi/2+2*η≤β ‖x‖ ∧ β ‖x‖≤0))
    (hreal : ‖x‖<R → θ ‖x‖=0 ∧ τ ‖x‖=0 ∧ β ‖x‖=0 ∧ deriv θ ‖x‖=0 ∧ deriv β ‖x‖=0)
    (hC : 0≤C) (hE : ‖E‖≤C)
    (hPot : R≤‖x‖ → ‖Complex.exp (((-(β ‖x‖):ℝ):ℂ)*Complex.I)*(1+Complex.I*(τ ‖x‖:ℂ))*
       Complex.exp ((2*θ ‖x‖:ℂ)*Complex.I)*(mol.continuumRadialPotential (continuumDirection x) (continuumContourQ ‖x‖ (θ ‖x‖))-E)‖≤C) :
    continuumInteriorKineticLower J c v x-
      (M^2/(4*c)+C+if ‖x‖<R then |mol.potential x| else 0)*‖J none v x‖^2≤
      (continuumWeightedPhysicalDensity J mol R θ τ μ β E v x).re := by
  let r := ‖x‖
  let dir := continuumDirection x
  let jet := fun i => J i v x
  let V := jet none
  let D := continuumWeightedReducedDerivative 1 r 0 dir jet
  let a₂ := continuumWeightedAngularSq r 1 dir jet
  have hr : 0<r := norm_pos_iff.2 hx
  have hd := continuumDirection_sum_sq x hx
  have ha₂ := continuumWeightedAngularSq_nonneg r 1 dir jet hd
  obtain ⟨hrad,hang⟩ := continuumInteriorKinetic_coefficients hT hη hc₁ hcT hc₂ hProfile
  have hKin := continuumInteriorWeightedKinetic_lower V D hc hr ha₂ hM hrad hang
  have hstar : star (jet none)*jet none=((‖V‖^2:ℝ):ℂ) := by
    rw [mul_comm]
    change jet none*(starRingEnd ℂ) (jet none)=_
    rw [Complex.mul_conj,← Complex.sq_norm]
  unfold continuumWeightedPhysicalDensity
  rw [hμ,hμ',Real.exp_zero]
  unfold Molecule.continuumReducedPhysicalDensity
  by_cases hext : R≤r
  · rw [if_pos hext, mol.continuumInteriorContourDensity_identity r _ _ _ _ _ dir E jet hr.ne' hd]
    have hz := hPot hext
    let p := Complex.exp (((-(β r):ℝ):ℂ)*Complex.I)*(1+Complex.I*(τ r:ℂ))*
       Complex.exp ((2*θ r:ℂ)*Complex.I)*(mol.continuumRadialPotential dir (continuumContourQ r (θ r))-E)
    have hp : -C≤p.re := by
      have hh := (abs_le.mp (Complex.abs_re_le_norm p)).1
      change ‖p‖≤C at hz
      linarith
    have hp' := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖V‖)
    change continuumInteriorKineticLower J c v x- _ ≤
      (continuumInteriorWeightedKinetic (β r) (τ r) (deriv θ r) (deriv β r) r a₂ V D+p*((‖V‖^2:ℝ):ℂ)).re
    rw [Complex.add_re,show (p*((‖V‖^2:ℝ):ℂ)).re=p.re*‖V‖^2 by simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]]
    have hlt : ¬ ‖x‖<R := not_lt_of_ge hext
    rw [if_neg hlt]
    change _- (M^2/(4*c)+C+0)*‖V‖^2≤_
    unfold continuumInteriorKineticLower
    change c/4*‖D‖^2+c*(a₂/(2*r^2))-(M^2/(4*c)+C+0)*‖V‖^2≤_
    nlinarith only [hKin,hp']
  · have hlt : ‖x‖<R := lt_of_not_ge hext
    obtain ⟨ht,htau,hb,htp,hbp⟩ := hreal hlt
    rw [if_neg hext,ht,hb,htp,hbp]
    have hradEq := continuumWeightedTest_radial_pair 1 r 0 0 0 0 0 dir jet hr.ne' hd
    have hangEq := continuumWeightedTest_angular_pair 1 0 0 0 0 0 dir jet hd
    rw [continuumAngularJetPair_self] at hangEq
    have htest : continuumWeightedTestJet 1 0 0 0 0 0 dir jet none=star (jet none) := by simp [continuumWeightedTestJet]
    rw [hradEq,hangEq,htest]
    have hpEq : (-(mol.potential x:ℂ)-E)*star (jet none)*jet none=(-(mol.potential x:ℂ)-E)*((‖V‖^2:ℝ):ℂ) := by rw [mul_assoc,hstar]
    rw [hpEq]
    have hkinEq : (1/2:ℂ)*(Complex.exp (((0-0:ℝ):ℂ)*Complex.I)*
        continuumWeightedRadialProduct 0 0 0 ((1:ℂ)*jet none) D)+
      (1/2:ℂ)*(Complex.exp (((0-0:ℝ):ℂ)*Complex.I)*(1:ℂ)^2*
        (((∑ i : Fin 3,‖jet (some i)‖^2)-‖∑ i : Fin 3,(dir i:ℂ)*jet (some i)‖^2):ℝ)) =
      continuumInteriorWeightedKinetic 0 0 0 0 r a₂ V D := by
      unfold continuumInteriorWeightedKinetic a₂ continuumWeightedAngularSq V
      simp only [sub_self,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,Complex.ofReal_one,one_pow,add_zero,mul_zero,zero_add]
      push_cast
      field_simp
      simp [show (r:ℂ)≠0 by exact_mod_cast (ne_of_gt hr)]
    simp only [Complex.ofReal_one] at hkinEq ⊢
    rw [hkinEq]
    have hPotReal : -(|mol.potential x|+C)≤ (-(mol.potential x:ℂ)-E).re := by
      have h := Complex.abs_re_le_norm E
      have ha := le_abs_self (mol.potential x)
      simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re]
      linarith [(abs_le.mp h).2]
    have hPR := mul_le_mul_of_nonneg_right hPotReal (sq_nonneg ‖V‖)
    rw [Complex.add_re,show ((-(mol.potential x:ℂ)-E)*((‖V‖^2:ℝ):ℂ)).re=
      (-(mol.potential x:ℂ)-E).re*‖V‖^2 by simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero],if_pos hlt]
    rw [htau,hb,htp,hbp] at hKin
    unfold continuumInteriorKineticLower
    change c/4*‖D‖^2+c*(a₂/(2*r^2))-(M^2/(4*c)+C+|mol.potential x|)*‖V‖^2≤_
    nlinarith only [hKin,hPR]

end MolecularGround
