module

public import MolecularGround.Analysis.ContinuumWeightedInteriorKinetic

@[expose] public noncomputable section
namespace MolecularGround

/-- The density of the form on the inner part of the contour, where the phase varies and the weight is
one. The coefficient of the potential is explicit. -/
theorem Molecule.continuumInteriorContourDensity_identity (mol : Molecule)
    (r θ τ β θp βp : ℝ) (dir : R3) (E : ℂ) (v : Option (Fin 3)→ℂ)
    (hr : r≠0) (hdir : ∑ i : Fin 3, dir i^2=1) :
    let V := v none
    let D := continuumWeightedReducedDerivative 1 r 0 dir v
    let a₂ := continuumWeightedAngularSq r 1 dir v
    mol.continuumContourDensity r θ τ dir E (continuumWeightedTestJet 1 θ β 0 θp βp dir v) v =
      continuumInteriorWeightedKinetic β τ θp βp r a₂ V D+
      Complex.exp (((-β:ℝ):ℂ)*Complex.I)*(1+Complex.I*(τ:ℂ))*
        Complex.exp ((2*θ:ℂ)*Complex.I)*(mol.continuumRadialPotential dir (continuumContourQ r θ)-E)*
        ((‖V‖^2:ℝ):ℂ) := by
  intro V D a₂
  let p := Complex.exp ((θ:ℂ)*Complex.I)
  let b := Complex.exp (((-β:ℝ):ℂ)*Complex.I)
  let s : ℂ := 1+Complex.I*(τ:ℂ)
  have hp : p≠0 := Complex.exp_ne_zero _
  have hs : s≠0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp [s,Complex.mul_re] at h
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr
  have hrot : Complex.exp (((θ-β:ℝ):ℂ)*Complex.I)=p*b := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hp2 : p*p=Complex.exp ((2*θ:ℂ)*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hqp : continuumContourQP θ τ=p*s := rfl
  have hq : continuumContourQ r θ=(r:ℂ)*p := rfl
  have hRad :
      (1/(2*continuumContourQP θ τ))*continuumRadialJetPair r dir
        (continuumWeightedTestJet 1 θ β 0 θp βp dir v) v =
      (b/(2*s))*continuumWeightedRadialProduct 0 θp βp V D := by
    rw [continuumWeightedTest_radial_pair _ _ _ _ _ _ _ _ _ hr hdir,hrot,hqp]
    simp only [Complex.ofReal_one,one_mul]
    change 1/(2*(p*s))*(p*b*continuumWeightedRadialProduct 0 θp βp V D)=_
    field_simp
  have hAng :
      (continuumContourQP θ τ*(r:ℂ)^2/(2*(continuumContourQ r θ)^2))*
        continuumAngularJetPair dir (continuumWeightedTestJet 1 θ β 0 θp βp dir v) v=
      (b*s)*((a₂/(2*r^2):ℝ):ℂ) := by
    rw [continuumWeightedTest_angular_pair _ _ _ _ _ _ _ _ hdir,hrot,hqp,hq,continuumAngularJetPair_self]
    unfold a₂ continuumWeightedAngularSq
    push_cast
    field_simp
  have hV : star (v none)*v none=((‖V‖^2:ℝ):ℂ) := by
    rw [mul_comm]
    change v none*(starRingEnd ℂ) (v none)=_
    rw [Complex.mul_conj,← Complex.sq_norm]
  have hPot : continuumContourQP θ τ*(mol.continuumRadialPotential dir (continuumContourQ r θ)-E)*
      continuumWeightedTestJet 1 θ β 0 θp βp dir v none*v none =
      b*s*Complex.exp ((2*θ:ℂ)*Complex.I)*(mol.continuumRadialPotential dir (continuumContourQ r θ)-E)*
      ((‖V‖^2:ℝ):ℂ) := by
    unfold continuumWeightedTestJet
    rw [hrot,hqp,← hp2,← hV]
    norm_num
    ring
  unfold Molecule.continuumContourDensity
  rw [hRad,hAng,hPot]
  unfold continuumInteriorWeightedKinetic
  rfl

end MolecularGround
