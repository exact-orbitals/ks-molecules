module

public import MolecularGround.Analysis.ContinuumPhysicalForm
public import MolecularGround.Analysis.ContinuumContourDensity
public import MolecularGround.Analysis.ContinuumWeakRadialPairing

/-! Integral of the physical contour form density, then exact
cancellation of the real radial total derivative for weak H¹ fields. -/

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section
namespace MolecularGround

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def continuumFormDensity (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (mol : Molecule) (E : ℂ) (A : ContinuumBoundedCoefficients) (u v : H) (x : R3) : ℂ :=
  (1/2:ℂ)*(∑ i : Fin 3,inner ℂ (J (some i) u x) (J (some i) v x)) -
    inner ℂ (J none u x) (mol.potential x • J none v x) -
    E*inner ℂ (J none u x) (J none v x) +
    ∑ i,∑ j,inner ℂ (J i u x) (A.value i j x*J j v x)

theorem continuumFormDensity_integral
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (E : ℂ) (A : ContinuumBoundedCoefficients) (u v : H) :
    Integrable (continuumFormDensity J mol E A u v) ∧
      inner ℂ u (continuumTotalContourForm J W E A v) =
        ∫ x, continuumFormDensity J mol E A u v x := by
  have hKin (i : Fin 3) : Integrable (fun x => inner ℂ (J (some i) u x) (J (some i) v x)) :=
    L2.integrable_inner (𝕜:=ℂ) _ _
  have hPot : Integrable (fun x => inner ℂ (J none u x) (mol.potential x • J none v x)) := by
    apply (L2.integrable_inner (𝕜:=ℂ) (J none u) (W v)).congr
    filter_upwards [hW v] with x hx
    rw [hx]
  have hMass : Integrable (fun x => inner ℂ (J none u x) (J none v x)) :=
    L2.integrable_inner (𝕜:=ℂ) _ _
  have hCorr (i j : ContinuumJetIndex) : Integrable (fun x => inner ℂ (J i u x) (A.value i j x*J j v x)) := by
    apply (L2.integrable_inner (𝕜:=ℂ) (J i u) (A.multiplier i j (J j v))).congr
    filter_upwards [continuumBoundedMultiplier_ae _ _ _ _ _ (J j v)] with x hx
    change (A.multiplier i j (J j v)) x = A.value i j x*J j v x at hx
    rw [hx]
  have h1 : Integrable (fun x => (1/2:ℂ)*(∑ i : Fin 3,inner ℂ (J (some i) u x) (J (some i) v x))) :=
    (integrable_finsetSum _ fun i _ => hKin i).const_mul _
  have h2 : Integrable (fun x => (1/2:ℂ)*(∑ i : Fin 3,inner ℂ (J (some i) u x) (J (some i) v x))-
    inner ℂ (J none u x) (mol.potential x • J none v x)) := h1.sub hPot
  have h3 : Integrable (fun x => E*inner ℂ (J none u x) (J none v x)) := hMass.const_mul E
  have h4 : Integrable (fun x => (1/2:ℂ)*(∑ i : Fin 3,inner ℂ (J (some i) u x) (J (some i) v x))-
    inner ℂ (J none u x) (mol.potential x • J none v x)-E*inner ℂ (J none u x) (J none v x)) := h2.sub h3
  have h5 : Integrable (fun x => ∑ i,∑ j,inner ℂ (J i u x) (A.value i j x*J j v x)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hCorr i j
  refine ⟨h4.add h5,?_⟩
  rw [continuumTotalContourForm_pairing J W mol hW]
  unfold continuumFormDensity
  rw [integral_add h4 h5,integral_sub h2 h3,integral_sub h1 hPot,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun i _ => hKin i),integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hCorr i j)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => hCorr i j)]

theorem continuumFormDensity_integrable
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (E : ℂ) (A : ContinuumBoundedCoefficients) (u v : H) :
    Integrable (continuumFormDensity J mol E A u v) :=
  (continuumFormDensity_integral J W mol hW E A u v).1

theorem continuumTotalContourForm_integralDensity
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v, W v =ᵐ[volume] (fun x => mol.potential x • J none v x))
    (E : ℂ) (A : ContinuumBoundedCoefficients) (u v : H) :
    inner ℂ u (continuumTotalContourForm J W E A v) =
      ∫ x, continuumFormDensity J mol E A u v x :=
  (continuumFormDensity_integral J W mol hW E A u v).2

end Generic

/-- Reduced physical density expressed in Cartesian measure. On the real
interior this uses the Coulomb potential, even at nuclei; outside
it uses the exact deformed radial branch and kinetic coefficients. -/
def Molecule.continuumReducedPhysicalDensity (mol : Molecule) (R : ℝ) (θ τ : ℝ→ℝ)
    (E : ℂ) (x : R3) (w v : ContinuumJetIndex → ℂ) : ℂ :=
  if R≤‖x‖ then mol.continuumContourDensity ‖x‖ (θ ‖x‖) (τ ‖x‖)
    (continuumDirection x) E w v
  else (1/2:ℂ)*continuumRadialJetPair ‖x‖ (continuumDirection x) w v+
    (1/2:ℂ)*continuumAngularJetPair (continuumDirection x) w v+
    (-(mol.potential x:ℂ)-E)*w none*v none

theorem continuumComplex_inner_eq_star (a b : ℂ) : inner ℂ a b=star a*b := by
  simp [RCLike.inner_apply,Complex.star_def,mul_comm]

theorem continuumPhysicalRadialJetPair_inner (u v : R3→ℂ) (g h : Fin 3→R3→ℂ)
    (x : R3) :
    continuumPhysicalRadialJetPair (continuumDirection x)
      (fun i => star (match i with | none => u x | some j => g j x))
      (fun i => match i with | none => v x | some j => h j x) =
      inner ℂ (continuumWeakRadialJet g x) (continuumWeakRadialJet h x) := by
  unfold continuumPhysicalRadialJetPair continuumWeakRadialJet
  rw [continuumComplex_inner_eq_star,star_sum]
  simp [Complex.real_smul,star_mul,Complex.star_def,mul_comm]

theorem continuumRadialJetPair_inner (u v : R3→ℂ) (g h : Fin 3→R3→ℂ)
    (x : R3) :
    continuumRadialJetPair ‖x‖ (continuumDirection x)
      (fun i => star (match i with | none => u x | some j => g j x))
      (fun i => match i with | none => v x | some j => h j x) =
      inner ℂ (continuumWeakReducedRadialJet u g x) (continuumWeakReducedRadialJet v h x) := by
  unfold continuumRadialJetPair continuumWeakReducedRadialJet continuumWeakRadialJet
  rw [continuumComplex_inner_eq_star,star_add,star_sum]
  simp [Complex.real_smul,star_mul,Complex.star_def,div_eq_mul_inv,mul_comm]

section Generic2
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact pointwise identity; integrating the last two terms uses the proved
weak radial sesquilinear cancellation. -/
theorem continuumFormDensity_pointwise
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule)
    (θ τ : ℝ→ℝ) (hθ : Measurable θ) (hτm : Measurable τ) (E : ℂ)
    (R T : ℝ) (hR : 0<R) (hT : 0≤T)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (u v : H) (x : R3) (hx : x≠0) :
    let w : ContinuumJetIndex→ℂ := fun i => star (J i u x)
    let z : ContinuumJetIndex→ℂ := fun i => J i v x
    continuumFormDensity J mol E
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ) u v x =
      mol.continuumReducedPhysicalDensity R θ τ E x w z+
        (1/2:ℂ)*(continuumPhysicalRadialJetPair (continuumDirection x) w z-
          continuumRadialJetPair ‖x‖ (continuumDirection x) w z) := by
  intro w z
  have hrep :
      continuumFormDensity J mol E
        (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ) u v x =
      continuumRealDensity (-(mol.potential x:ℂ)) E w z+
        ∑ i,∑ j,(mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ).value i j x*w i*z j := by
    unfold continuumFormDensity continuumRealDensity w z
    simp_rw [continuumComplex_inner_eq_star,Complex.real_smul]
    have hsum (i : ContinuumJetIndex) :
        (∑ j,star (J i u x)*((mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ).value i j x*J j v x)) =
        ∑ j,(mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ).value i j x*star (J i u x)*J j v x := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    simp_rw [hsum]
    ring
  rw [hrep]
  unfold Molecule.continuumReducedPhysicalDensity Molecule.continuumPhysicalContourCoefficients
  dsimp only
  by_cases hxt : R≤‖x‖
  · simp only [hxt,if_true]
    have hdir : ‖continuumDirection x‖=1 := continuumDirection_norm x hx
    have hrad := mol.continuumRadialPotential_real (continuumDirection x) hdir ‖x‖
      (fun a => (hQ a).trans hxt)
    have hradx : ‖x‖ • continuumDirection x=x := by
      unfold continuumDirection
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.2 hx),one_smul]
    rw [hradx] at hrad
    rw [← hrad]
    unfold Molecule.continuumPhysicalContourRaw
    exact mol.continuumContourDensity_identity ‖x‖ (θ ‖x‖) (τ ‖x‖) (continuumDirection x) E w z
      (norm_ne_zero_iff.2 hx)
  · simp [hxt]
    unfold continuumRealDensity continuumAngularJetPair
    ring

end Generic2
end MolecularGround
