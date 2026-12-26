module
public import MolecularGround.Analysis.ContinuumReducedFormCancellation
public import MolecularGround.Analysis.ContinuumRealWarpDensity
open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal
@[expose] public noncomputable section
namespace MolecularGround

def Molecule.continuumComplexReducedPhysicalDensity (mol : Molecule) (R : ℝ) (θ τ : ℝ→ℂ)
    (E : ℂ) (x : R3) (w v : ContinuumJetIndex→ℂ) : ℂ :=
  if R≤‖x‖ then
    continuumComplexReducedDensity ‖x‖ (continuumComplexContourQ ‖x‖ (θ ‖x‖))
      (continuumComplexContourQP (θ ‖x‖) (τ ‖x‖))
      (mol.continuumRadialPotential (continuumDirection x) (continuumComplexContourQ ‖x‖ (θ ‖x‖))) E
      (continuumDirection x) w v
  else (1/2:ℂ)*continuumRadialJetPair ‖x‖ (continuumDirection x) w v+
    (1/2:ℂ)*continuumAngularJetPair (continuumDirection x) w v+
    (-(mol.potential x:ℂ)-E)*w none*v none

theorem continuumComplexContourDensity_identity (r : ℝ) (q p U U₀ E : ℂ)
    (dir : R3) (w v : ContinuumJetIndex→ℂ) (hr : r≠0) :
    continuumRealDensity U₀ E w v+
      (∑ i,∑ j,continuumContourDifferenceMatrix (1/(2*p)-1/2) (p*(r:ℂ)^2/(2*q^2)-1/2)
        (p*(U-E)-(U₀-E)) r dir i j*w i*v j) =
        continuumComplexReducedDensity r q p U E dir w v+
          (1/2:ℂ)*(continuumPhysicalRadialJetPair dir w v-continuumRadialJetPair r dir w v) := by
  rw [continuumContourDifferenceMatrix_pair _ _ _ _ _ _ _ hr]
  unfold continuumRealDensity continuumComplexReducedDensity continuumRadialJetPair continuumAngularJetPair continuumPhysicalRadialJetPair
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumFormDensity_complex_pointwise
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule)
    (A : ContinuumBoundedCoefficients) (θ τ : ℝ→ℂ) (E : ℂ) (R : ℝ)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (hA : ∀ i j x,A.value i j x=if R≤‖x‖ then mol.continuumComplexContourRaw θ τ E i j x else 0)
    (u v : H) (x : R3) (hx : x≠0) :
    let w : ContinuumJetIndex→ℂ := fun i=>star (J i u x)
    let z : ContinuumJetIndex→ℂ := fun i=>J i v x
    continuumFormDensity J mol E A u v x =
      mol.continuumComplexReducedPhysicalDensity R θ τ E x w z+
      (1/2:ℂ)*(continuumPhysicalRadialJetPair (continuumDirection x) w z-
        continuumRadialJetPair ‖x‖ (continuumDirection x) w z) := by
  intro w z
  have hrep :
      continuumFormDensity J mol E
        A u v x =
      continuumRealDensity (-(mol.potential x:ℂ)) E w z+
        ∑ i,∑ j,A.value i j x*w i*z j := by
    unfold continuumFormDensity continuumRealDensity w z
    simp_rw [continuumComplex_inner_eq_star,Complex.real_smul]
    have hsum (i : ContinuumJetIndex) :
        (∑ j,star (J i u x)*(A.value i j x*J j v x)) =
        ∑ j,A.value i j x*star (J i u x)*J j v x := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    simp_rw [hsum]
    ring

  rw [hrep]
  unfold Molecule.continuumComplexReducedPhysicalDensity
  simp_rw [hA]
  by_cases hxt : R≤‖x‖
  · simp only [hxt,ite_true]
    have hdir : ‖continuumDirection x‖=1 := continuumDirection_norm x hx
    have hrad := mol.continuumRadialPotential_real (continuumDirection x) hdir ‖x‖ (fun a=>(hQ a).trans hxt)
    have hradx : ‖x‖ • continuumDirection x=x := by
      unfold continuumDirection
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.2 hx),one_smul]
    rw [hradx] at hrad
    rw [←hrad]
    unfold Molecule.continuumComplexContourRaw
    exact continuumComplexContourDensity_identity ‖x‖ _ _ _ _ E (continuumDirection x) w z (norm_ne_zero_iff.2 hx)
  · simp [hxt]
    unfold continuumRealDensity continuumAngularJetPair
    ring

theorem continuumTotalContourForm_complex_density
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • J none v x)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i=>J (some i) u))
    (A : ContinuumBoundedCoefficients) (θ τ : ℝ→ℂ) (E : ℂ) (R : ℝ)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (hA : ∀ i j x,A.value i j x=if R≤‖x‖ then mol.continuumComplexContourRaw θ τ E i j x else 0)
    (u v : H) :
    Integrable (fun x=>mol.continuumComplexReducedPhysicalDensity R θ τ E x (fun i=>star (J i u x)) (fun i=>J i v x)) volume ∧
    inner ℂ u (continuumTotalContourForm J W E A v)=
      ∫ x,mol.continuumComplexReducedPhysicalDensity R θ τ E x (fun i=>star (J i u x)) (fun i=>J i v x) := by
  apply continuumTotalContourForm_reduced_density_integral J W mol hW hG E A u v
  exact continuumFormDensity_complex_pointwise J mol A θ τ E R hQ hA u v

end MolecularGround
