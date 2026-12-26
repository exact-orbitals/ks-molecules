module

public import MolecularGround.Analysis.ContinuumExactWeakForm
public import MolecularGround.Analysis.ContinuumPlateauDensity
public import MolecularGround.Analysis.ContinuumPlateauWeakTests
public import MolecularGround.Analysis.ContinuumPlateauAnalytic

/-! A source-free plateau of the physical contour weak form is the
ordinary Cartesian distributional equation with the rotated Coulomb
coefficient. The exact weak radial cancellation removes its extra jet. -/

open MeasureTheory Filter Set Metric
open scoped ContDiff Laplacian InnerProductSpace ENNReal

@[expose] public noncomputable section
namespace MolecularGround

def continuumTestJet (η : R3→ℝ) (x : R3) : ContinuumJetIndex→ℂ
  | none => (η x:ℂ)
  | some i => ((partialDeriv i η x:ℝ):ℂ)

def continuumFieldJet (u : R3→ℂ) (g : Fin 3→R3→ℂ) (x : R3) : ContinuumJetIndex→ℂ
  | none => u x
  | some i => g i x

def Molecule.continuumPlateauRealCoefficient (mol : Molecule) (α : ℝ) (E : ℂ) (x : R3) : ℂ :=
  2*Complex.exp ((2*α:ℂ)*Complex.I)*
    (mol.continuumRadialPotential (continuumDirection x) ((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))-E)

private theorem continuumTestJet_zero (η : R3→ℝ) (hη : IsTest η)
    {x : R3} (hx : x∉tsupport η) (i : ContinuumJetIndex) : continuumTestJet η x i=0 := by
  cases i with
  | none => simp [continuumTestJet,image_eq_zero_of_notMem_tsupport hx]
  | some i => simp [continuumTestJet,continuumTest_partialDeriv_zero hη i hx]

theorem continuumPlateauTest_density_pointwise
    (mol : Molecule) (R α : ℝ) (θ τ : ℝ→ℝ) (E : ℂ) (Ω : Set R3)
    (hR : 0<R) (hplateau : ∀ x∈Ω, R≤‖x‖ ∧ θ ‖x‖=α ∧ τ ‖x‖=0)
    (η : R3→ℝ) (hη : IsTest η) (hηΩ : tsupport η⊆Ω)
    (u : R3→ℂ) (g : Fin 3→R3→ℂ) (x : R3) :
    let w := continuumTestJet η x
    let z := continuumFieldJet u g x
    mol.continuumReducedPhysicalDensity R θ τ E x w z =
      (Complex.exp (-(α:ℂ)*Complex.I)/2)*
        ((∑ i : Fin 3,w (some i)*z (some i))+
          continuumRadialJetPair ‖x‖ (continuumDirection x) w z-
          continuumPhysicalRadialJetPair (continuumDirection x) w z)+
      Complex.exp ((α:ℂ)*Complex.I)*
        (mol.continuumRadialPotential (continuumDirection x) ((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))-E)*
        w none*z none := by
  intro w z
  by_cases hx : x∈Ω
  · obtain ⟨hxr,hθ,hτ⟩ := hplateau x hx
    have hr : ‖x‖≠0 := (hR.trans_le hxr).ne'
    unfold Molecule.continuumReducedPhysicalDensity
    rw [if_pos hxr,hθ,hτ,mol.continuumContourDensity_plateau ‖x‖ α (continuumDirection x) E w z hr]
    unfold continuumAngularJetPair
    ring
  · have hz (i : ContinuumJetIndex) : w i=0 :=
      continuumTestJet_zero η hη (fun h => hx (hηΩ h)) i
    unfold Molecule.continuumReducedPhysicalDensity
    split <;>
      simp [Molecule.continuumContourDensity,continuumRadialJetPair,continuumPhysicalRadialJetPair,
        continuumAngularJetPair,hz]

private theorem continuumPlateauTest_cross_zero
    {u : R3→ℂ} {g : Fin 3→R3→ℂ} (h : HasH1Gradient u g) (η : R3→ℝ) (hη : IsTest η) :
    (∫ x,continuumRadialJetPair ‖x‖ (continuumDirection x) (continuumTestJet η x) (continuumFieldJet u g x)) =
      ∫ x,continuumPhysicalRadialJetPair (continuumDirection x) (continuumTestJet η x) (continuumFieldJet u g x) := by
  have hr (x : R3) :
      continuumRadialJetPair ‖x‖ (continuumDirection x) (continuumTestJet η x) (continuumFieldJet u g x) =
      inner ℂ (continuumWeakReducedRadialJet (fun x => (η x:ℂ)) (fun i x => ((partialDeriv i η x:ℝ):ℂ)) x)
        (continuumWeakReducedRadialJet u g x) := by
    have hh := continuumRadialJetPair_inner (fun x => (η x:ℂ)) u
      (fun i x => ((partialDeriv i η x:ℝ):ℂ)) g x
    have hw : (fun i => star (match i with | none => (η x:ℂ) | some j => ((partialDeriv j η x:ℝ):ℂ))) =
        continuumTestJet η x := by
      funext i
      cases i <;> simp [continuumTestJet]
    have hv : (fun i => match i with | none=>u x | some j=>g j x)=continuumFieldJet u g x := by
      funext i; cases i <;> rfl
    exact (congrArg₂ (continuumRadialJetPair ‖x‖ (continuumDirection x)) hw hv).symm.trans hh
  have hp (x : R3) :
      continuumPhysicalRadialJetPair (continuumDirection x) (continuumTestJet η x) (continuumFieldJet u g x) =
      inner ℂ (continuumWeakRadialJet (fun i x => ((partialDeriv i η x:ℝ):ℂ)) x)
        (continuumWeakRadialJet g x) := by
    have hh := continuumPhysicalRadialJetPair_inner (fun x => (η x:ℂ)) u
      (fun i x => ((partialDeriv i η x:ℝ):ℂ)) g x
    have hw : (fun i => star (match i with | none => (η x:ℂ) | some j => ((partialDeriv j η x:ℝ):ℂ))) =
        continuumTestJet η x := by
      funext i
      cases i <;> simp [continuumTestJet]
    have hv : (fun i => match i with | none=>u x | some j=>g j x)=continuumFieldJet u g x := by
      funext i; cases i <;> rfl
    exact (congrArg₂ (continuumPhysicalRadialJetPair (continuumDirection x)) hw hv).symm.trans hh
  simp_rw [hr,hp]
  exact continuumWeakReducedRadialJet_pairing (continuumTest_ofReal_hasH1Gradient η hη) h

private theorem continuumComplexPair_integrable {a b : R3→ℂ}
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    Integrable (fun x => inner ℂ (a x) (b x)) := by
  apply (L2.integrable_inner (𝕜:=ℂ) (ha.toLp a) (hb.toLp b)).congr
  filter_upwards [ha.coeFn_toLp,hb.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem continuumPlateauTest_weakEquation
    (mol : Molecule) (R α : ℝ) (θ τ : ℝ→ℝ) (E : ℂ) (Ω : Set R3)
    (hR : 0<R) (hplateau : ∀ x∈Ω, R≤‖x‖ ∧ θ ‖x‖=α ∧ τ ‖x‖=0)
    (η : R3→ℝ) (hη : IsTest η) (hηΩ : tsupport η⊆Ω)
    (u : R3→ℂ) (g : Fin 3→R3→ℂ) (h : HasH1Gradient u g)
    (hDI : Integrable (fun x => mol.continuumReducedPhysicalDensity R θ τ E x
      (continuumTestJet η x) (continuumFieldJet u g x)))
    (hD0 : (∫ x,mol.continuumReducedPhysicalDensity R θ τ E x
      (continuumTestJet η x) (continuumFieldJet u g x))=0) :
    (∫ x,Δ η x • u x) = ∫ x,η x • (mol.continuumPlateauRealCoefficient α E x*u x) := by
  let w := continuumTestJet η
  let z := continuumFieldJet u g
  let P := fun x => continuumPhysicalRadialJetPair (continuumDirection x) (w x) (z x)
  let Q := fun x => continuumRadialJetPair ‖x‖ (continuumDirection x) (w x) (z x)
  let K : R3→ℂ := fun x => ∑ i : Fin 3,partialDeriv i η x • g i x
  let V := fun x => (mol.continuumRadialPotential (continuumDirection x)
    ((‖x‖:ℂ)*Complex.exp ((α:ℂ)*Complex.I))-E)*(η x:ℂ)*u x
  let a := Complex.exp (-(α:ℂ)*Complex.I)/2
  let b := Complex.exp ((α:ℂ)*Complex.I)
  let D := fun x => mol.continuumReducedPhysicalDensity R θ τ E x (w x) (z x)
  have hηH := continuumTest_ofReal_hasH1Gradient η hη
  have hPI : Integrable P := by
    apply (continuumComplexPair_integrable (continuumWeakRadialJet_memLp hηH)
      (continuumWeakRadialJet_memLp h)).congr
    filter_upwards [] with x
    have hh := continuumPhysicalRadialJetPair_inner (fun x => (η x:ℂ)) u
      (fun i x => ((partialDeriv i η x:ℝ):ℂ)) g x
    have hw : (fun i => star (match i with | none => (η x:ℂ) | some j => ((partialDeriv j η x:ℝ):ℂ)))=w x := by
      funext i
      cases i <;> simp [w,continuumTestJet]
    have hz : (fun i => match i with | none=>u x | some j=>g j x)=z x := by
      funext i; cases i <;> rfl
    exact ((congrArg₂ (continuumPhysicalRadialJetPair (continuumDirection x)) hw hz).symm.trans hh).symm
  have hQI : Integrable Q := by
    apply (continuumComplexPair_integrable (continuumWeakReducedRadialJet_memLp hηH)
      (continuumWeakReducedRadialJet_memLp h)).congr
    filter_upwards [] with x
    have hh := continuumRadialJetPair_inner (fun x => (η x:ℂ)) u
      (fun i x => ((partialDeriv i η x:ℝ):ℂ)) g x
    have hw : (fun i => star (match i with | none => (η x:ℂ) | some j => ((partialDeriv j η x:ℝ):ℂ)))=w x := by
      funext i
      cases i <;> simp [w,continuumTestJet]
    have hz : (fun i => match i with | none=>u x | some j=>g j x)=z x := by
      funext i; cases i <;> rfl
    exact ((congrArg₂ (continuumRadialJetPair ‖x‖ (continuumDirection x)) hw hz).symm.trans hh).symm
  have hKi (i : Fin 3) : Integrable (fun x => partialDeriv i η x • g i x) :=
    memLp_one_iff_integrable.1 ((hη.partialDeriv i).memLp.smul (h.memLp_gradient i))
  have hKI : Integrable K := integrable_finsetSum _ fun i _ => hKi i
  have hD (x : R3) : D x=a*(K x+Q x-P x)+b*V x := by
    have hh := continuumPlateauTest_density_pointwise mol R α θ τ E Ω hR hplateau η hη hηΩ u g x
    change D x=_ at hh
    rw [hh]
    simp only [a,b,K,Q,P,V,w,z,continuumTestJet,continuumFieldJet,Complex.real_smul]
    ring

  have hA : Integrable (fun x => a*(K x+Q x-P x)) :=
    ((hKI.add hQI).sub hPI).const_mul a
  have hb : b≠0 := Complex.exp_ne_zero _
  have hVI : Integrable V := by
    apply ((hDI.sub hA).const_mul b⁻¹).congr
    filter_upwards [] with x
    change b⁻¹*(D x-a*(K x+Q x-P x))=V x
    rw [hD,add_sub_cancel_left,← mul_assoc,inv_mul_cancel₀ hb,one_mul]
  have hB : Integrable (fun x => b*V x) := hVI.const_mul b
  have hKQ : Integrable (fun x=>K x+Q x) := hKI.add hQI
  have hC : (∫ x,Q x)=∫ x,P x := continuumPlateauTest_cross_zero h η hη
  have hZ : a*(∫ x,K x)+b*(∫ x,V x)=0 := by
    change (∫ x,D x)=0 at hD0
    simp_rw [hD] at hD0
    rw [integral_add hA hB,integral_const_mul,integral_const_mul,
      integral_sub hKQ hPI,integral_add hKI hQI,hC,add_sub_cancel_right] at hD0
    exact hD0
  have hL : (∫ x,Δ η x • u x)=-(∫ x,K x) := by
    rw [continuumWeakGradient_laplacianTest h η hη]
    unfold K
    rw [integral_finsetSum _ fun i _ => hKi i]
  have hRHS : (∫ x,η x • (mol.continuumPlateauRealCoefficient α E x*u x)) =
      (2*Complex.exp ((2*α:ℂ)*Complex.I))*(∫ x,V x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    unfold Molecule.continuumPlateauRealCoefficient V
    simp [Complex.real_smul]
    ring
  rw [hL,hRHS]
  have hba : 2*b*a=1 := by
    unfold a b
    rw [show -(α:ℂ)*Complex.I=-((α:ℂ)*Complex.I) by ring,Complex.exp_neg]
    field_simp [Complex.exp_ne_zero ((α:ℂ)*Complex.I)]
  have hb2 : b*b=Complex.exp ((2*α:ℂ)*Complex.I) := by
    unfold b
    rw [← Complex.exp_add]
    congr 1
    ring
  linear_combination -2*b*hZ + (∫ x,K x)*hba + 2*(∫ x,V x)*hb2

end MolecularGround
