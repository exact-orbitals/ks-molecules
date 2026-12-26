module

public import MolecularGround.Analysis.ContinuumWeightedContourDensity
public import MolecularGround.Analysis.ContinuumAngularEnergy

/-! The weighted density of the form on the exterior, and the pointwise lower bound of the basic
estimate. -/

@[expose] public noncomputable section
namespace MolecularGround

private theorem continuum_star_mul_self (v : ℂ) : star v*v=(‖v‖^2:ℝ) := by
  rw [mul_comm]
  change v*(starRingEnd ℂ) v=_
  rw [Complex.mul_conj,← Complex.sq_norm]

def continuumWeightedAngularSq (r m : ℝ) (dir : R3) (v : Option (Fin 3)→ℂ) : ℝ :=
  r^2*m^2*((∑ i : Fin 3,‖v (some i)‖^2)-‖∑ i : Fin 3,(dir i:ℂ)*v (some i)‖^2)

theorem continuumWeightedAngularSq_nonneg (r m : ℝ) (dir : R3) (v : Option (Fin 3)→ℂ)
    (hdir : ∑ i : Fin 3,dir i^2=1) : 0≤continuumWeightedAngularSq r m dir v := by
  have h := continuum_angular_energy_split (fun i : Fin 3 => dir i) (fun i => v (some i)) hdir
  simp only [Complex.real_smul] at h
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun i (_ : i∈Finset.univ) =>
    Finset.sum_nonneg (s:=Finset.univ) (fun j (_ : j∈Finset.univ) =>
      sq_nonneg ‖(dir i:ℂ)*v (some j)-(dir j:ℂ)*v (some i)‖))
  unfold continuumWeightedAngularSq
  apply mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

theorem continuumAngularJetPair_self (dir : R3) (v : Option (Fin 3)→ℂ) :
    continuumAngularJetPair dir (fun i => star (v i)) v =
      (((∑ i : Fin 3,‖v (some i)‖^2)-‖∑ i : Fin 3,(dir i:ℂ)*v (some i)‖^2):ℝ) := by
  unfold continuumAngularJetPair continuumPhysicalRadialJetPair
  have hs : (∑ i : Fin 3,(dir i:ℂ)*star (v (some i)))=star (∑ i : Fin 3,(dir i:ℂ)*v (some i)) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [star_mul,mul_comm]
  rw [hs,continuum_star_mul_self]
  simp_rw [continuum_star_mul_self]
  push_cast
  rfl

private theorem continuumPhaseFactor (θ β : ℝ) :
    Complex.exp (((θ-β:ℝ):ℂ)*Complex.I) =
      Complex.exp ((θ:ℂ)*Complex.I)*Complex.exp (((-β:ℝ):ℂ)*Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem continuumPhaseDouble (θ : ℝ) :
    Complex.exp ((θ:ℂ)*Complex.I)*Complex.exp ((θ:ℂ)*Complex.I)=
      Complex.exp ((2*θ:ℂ)*Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  ring

theorem Molecule.continuumWeightedContourDensity_exterior_identity (mol : Molecule)
    (m r θ τ η μp θp energyArg Eabs : ℝ) (dir : R3) (v : Option (Fin 3)→ℂ)
    (hr : r≠0) (hdir : ∑ i : Fin 3,dir i^2=1) (hEabs : 0≤Eabs) :
    let E := (Eabs:ℂ)*Complex.exp ((energyArg:ℂ)*Complex.I)
    let Z := ∑ j, mol.charge j
    let err := mol.continuumRadialPotential dir (continuumContourQ r θ) +
      (Z:ℂ)*(continuumContourQ r θ)⁻¹
    mol.continuumContourDensity r θ τ dir E
      (continuumWeightedTestJet m θ (-Real.pi/2+2*η) μp θp 0 dir v) v =
      continuumExteriorWeightedForm η θ τ (2*θ+energyArg) r Eabs Z
        (continuumWeightedAngularSq r m dir v) μp θp err ((m:ℂ)*v none)
        (continuumWeightedReducedDerivative m r μp dir v) := by
  intro E Z err
  let β := -Real.pi/2+2*η
  let slope := 1+Complex.I*(τ:ℂ)
  let p := Complex.exp ((θ:ℂ)*Complex.I)
  let b := Complex.exp (((-β:ℝ):ℂ)*Complex.I)
  let S := ∑ i : Fin 3,(dir i:ℂ)*v (some i)
  let V := (m:ℂ)*v none
  let D := continuumWeightedReducedDerivative m r μp dir v
  let X := continuumWeightedRadialProduct μp θp 0 V D
  have hp : p≠0 := Complex.exp_ne_zero _
  have hsl : slope≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp [slope,Complex.add_re,Complex.mul_re] at hh
  have hrc : (r:ℂ)≠0 := by exact_mod_cast hr
  have hrot : Complex.exp (((θ-β:ℝ):ℂ)*Complex.I)=p*b := continuumPhaseFactor θ β
  have hp2 : p*p=Complex.exp ((2*θ:ℂ)*Complex.I) := continuumPhaseDouble θ
  have hEphase : p*p*Complex.exp ((energyArg:ℂ)*Complex.I)=Complex.exp (((2*θ+energyArg:ℝ):ℂ)*Complex.I) := by
    rw [hp2,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hqp : continuumContourQP θ τ=p*slope := rfl
  have hq : continuumContourQ r θ=(r:ℂ)*p := rfl
  have hRad :
      (1/(2*continuumContourQP θ τ))*
        continuumRadialJetPair r dir (continuumWeightedTestJet m θ β μp θp 0 dir v) v =
      (b/(2*slope))*X := by
    rw [continuumWeightedTest_radial_pair _ _ _ _ _ _ _ _ _ hr hdir,hrot,hqp]
    change 1/(2*(p*slope))*(p*b*X) = _
    field_simp
  have hAng :
      (continuumContourQP θ τ*(r:ℂ)^2/(2*(continuumContourQ r θ)^2))*
        continuumAngularJetPair dir (continuumWeightedTestJet m θ β μp θp 0 dir v) v =
      (b*slope)*((continuumWeightedAngularSq r m dir v/(2*r^2):ℝ):ℂ) := by
    rw [continuumWeightedTest_angular_pair _ _ _ _ _ _ _ _ hdir,hrot,hqp,hq,continuumAngularJetPair_self]
    unfold continuumWeightedAngularSq
    push_cast
    field_simp
  have hV : (m:ℂ)^2*star (v none)*v none=(‖V‖^2:ℝ) := by
    unfold V
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    push_cast
    rw [mul_assoc,continuum_star_mul_self]
    norm_cast
  have hU : mol.continuumRadialPotential dir (continuumContourQ r θ)=
      -(Z:ℂ)*(continuumContourQ r θ)⁻¹+err := by
    unfold err
    ring
  have hPot :
      continuumContourQP θ τ*(mol.continuumRadialPotential dir (continuumContourQ r θ)-E)*
        continuumWeightedTestJet m θ β μp θp 0 dir v none*v none =
      (-(b*slope*p))*((Z/r*‖V‖^2:ℝ):ℂ)+
      (-(b*slope*Complex.exp (((2*θ+energyArg:ℝ):ℂ)*Complex.I)))*((Eabs*‖V‖^2:ℝ):ℂ)+
      (b*slope*Complex.exp ((2*θ:ℂ)*Complex.I)*err)*(‖V‖^2:ℝ) := by
    unfold continuumWeightedTestJet
    rw [hrot,hqp,hU,hq]
    unfold E
    rw [← hp2,← hEphase,← hV]
    push_cast
    field_simp
    push_cast at hV
    linear_combination (-(Z:ℂ)*b-p*(r:ℂ)*(Eabs:ℂ)*Complex.exp ((energyArg:ℂ)*Complex.I)*b)*hV
  change mol.continuumContourDensity r θ τ dir E (continuumWeightedTestJet m θ β μp θp 0 dir v) v = _
  unfold Molecule.continuumContourDensity
  rw [hRad,hAng,hPot]
  unfold continuumExteriorWeightedForm continuumExteriorPrincipal
  change _ = (b*slope⁻¹)*((‖D‖^2/2:ℝ):ℂ)+(b*slope)*((continuumWeightedAngularSq r m dir v/(2*r^2):ℝ):ℂ)+
    _+_+_+(b/(2*slope))*(X-star D*D)
  rw [continuum_star_mul_self]
  change _ = (b*slope⁻¹)*((‖D‖^2/2:ℝ):ℂ)+(b*slope)*((continuumWeightedAngularSq r m dir v/(2*r^2):ℝ):ℂ)+ (-(b*slope*p))*((Z/r*‖V‖^2:ℝ):ℂ)+(-(b*slope*Complex.exp (((2*θ+energyArg:ℝ):ℂ)*Complex.I)))*((Eabs*‖V‖^2:ℝ):ℂ)+(b*slope*Complex.exp (((2*θ:ℝ):ℂ)*Complex.I)*err)*(‖V‖^2:ℝ)+(b/(2*slope))*(X-(‖D‖^2:ℝ))
  push_cast
  ring

end MolecularGround
