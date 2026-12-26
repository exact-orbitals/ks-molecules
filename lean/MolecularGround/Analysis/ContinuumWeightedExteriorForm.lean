module

public import MolecularGround.Analysis.ContinuumWeightedFormIdentity
public import MolecularGround.Analysis.ContinuumExteriorCoercivity

open MeasureTheory Filter Set
open scoped ContDiff

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def continuumWeightedExteriorLower (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (mol : Molecule) (η Eabs : ℝ) (μ : ℝ→ℝ) (v : H) (x : R3) : ℝ :=
  let r := ‖x‖
  let m := Real.exp (μ r)
  let dir := continuumDirection x
  let jet := fun i => J i v x
  let Z := ∑ a, mol.charge a
  let V := (m:ℂ)*jet none
  let D := continuumWeightedReducedDerivative m r (deriv μ r) dir jet
  (Real.sin η/8)*‖D‖^2+(Real.sin η/2)*(continuumWeightedAngularSq r m dir jet/(2*r^2))+
    (Real.sin η*Z/4)*(‖V‖^2/r)+(Real.sin η/2)*(Eabs*‖V‖^2)

theorem continuumDirection_sum_sq (x : R3) (hx : x≠0) :
    ∑ i : Fin 3,(continuumDirection x i)^2=1 := by
  have hn := continuumDirection_norm x hx
  rw [PiLp.norm_eq_of_L2] at hn
  have hs := Real.sq_sqrt (Finset.sum_nonneg (fun i (_:i∈Finset.univ) => sq_nonneg ‖continuumDirection x i‖))
  rw [hn] at hs
  simpa [Real.norm_eq_abs,sq_abs] using hs.symm

theorem continuumWeightedPhysicalDensity_exterior_coercive
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule)
    (θ τ μ β : ℝ→ℝ) (δ η energyArg Eabs R ε σ : ℝ) (v : H) (x : R3)
    (hη : 0<η) (hδ : 12*η<δ) (hδ' : δ<Real.pi/16) (hR : 0<R) (hx : R≤‖x‖)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (hθ : 4*η≤θ ‖x‖) (hθ' : θ ‖x‖≤Real.pi/2+δ)
    (hτ : 0≤τ ‖x‖) (hτ' : τ ‖x‖≤η)
    (hβ : β ‖x‖= -Real.pi/2+2*η) (hβ' : deriv β ‖x‖=0)
    (hE : 0≤Eabs)
    (hRsmall : (∑ a,6*mol.charge a*‖mol.position a‖)/‖x‖≤Real.sin η*(∑ a, mol.charge a)/4)
    (hP : (4*η≤2*θ ‖x‖+energyArg ∧ 2*θ ‖x‖+energyArg≤Real.pi-4*η) ∨
      Eabs*‖x‖≤Real.sin η*(∑ a, mol.charge a)/8)
    (hε : 0≤ε) (hσ : 0≤σ)
    (hm : |deriv μ ‖x‖| * Real.sqrt ‖x‖≤ε) (hdθ : |deriv θ ‖x‖| * Real.sqrt ‖x‖≤σ)
    (hsmallD : (2*ε+σ)/4+(ε^2+σ*ε)/2≤Real.sin η/8)
    (hsmallV : (2*ε+σ)/4+(ε^2+σ*ε)/2≤Real.sin η*(∑ a, mol.charge a)/4) :
    continuumWeightedExteriorLower J mol η Eabs μ v x≤
      (continuumWeightedPhysicalDensity J mol R θ τ μ β
        ((Eabs:ℂ)*Complex.exp ((energyArg:ℂ)*Complex.I)) v x).re := by
  have hr : 0<‖x‖ := hR.trans_le hx
  have hx0 := norm_pos_iff.1 hr
  have hdir := continuumDirection_sum_sq x hx0
  have hdn := continuumDirection_norm x hx0
  have hZ : 0≤∑ a, mol.charge a := Finset.sum_nonneg (fun a _ => (mol.charge_pos a).le)
  have hC : 0≤∑ a,6*mol.charge a*‖mol.position a‖ := Finset.sum_nonneg (fun a _ => by have hh := (mol.charge_pos a).le; positivity)
  have hq : ‖continuumContourQ ‖x‖ (θ ‖x‖)‖=‖x‖ := by
    simp [continuumContourQ,Complex.norm_exp,Complex.mul_re,Complex.norm_real]
  have herr := mol.continuumRadialPotential_remainder (continuumDirection x) hdn
    (continuumContourQ ‖x‖ (θ ‖x‖)) (fun a => by rw [hq];exact (hQ a).trans hx)
  rw [hq,← Complex.ofReal_sum] at herr
  unfold continuumWeightedPhysicalDensity Molecule.continuumReducedPhysicalDensity
  rw [if_pos hx,hβ,hβ']
  exact mol.continuumExteriorDensity_coercive (continuumDirection x) (fun i => J i v x)
    hη hδ hδ' hθ hθ' hτ hτ' hr hE hZ hdir hC herr hRsmall hP hε hσ hm hdθ hsmallD hsmallV

end MolecularGround
