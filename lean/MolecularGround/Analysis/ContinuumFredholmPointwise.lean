module
public import MolecularGround.Analysis.ContinuumFredholmPotential
public import MolecularGround.Analysis.ContinuumWeightedCoerciveAssembly
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumFredholmPointwise_exists
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (mol : Molecule)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R A θend α ρ T : ℝ) (hT : 0≤T) (hR : 0<R) (hRA : R≤A) (hρ : 0<ρ)
    (hQ : ∀ a,4*‖mol.position a‖+1≤R)
    (hleft : ∀ r≤R,θ r=0) (hright : ∀ r≥A,θ r=θend)
    (hτ : ∀ r, |r*deriv θ r|≤T)
    (hα : 0<2*θend+α) (hα' : 2*θend+α<Real.pi) :
    ∃ β : ℝ→ℝ, ∃ L a C M : ℝ, ContDiff ℝ ∞ β ∧ R≤L ∧ 0<L ∧ 0<a ∧ 0≤C ∧ 0≤M ∧
      (∀ r≤R,β r=0) ∧ (∀ r,|deriv θ r-deriv β r|≤M) ∧
      ∀ (v : H) (x : R3), x≠0 →
        a*(continuumWeightedKineticDensity J (fun _=>0) v x + ‖J none v x‖^2) ≤
        (continuumWeightedPhysicalDensity J mol R θ (fun r=>r*deriv θ r) (fun _=>0) β ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)) v x).re+
        (if ‖x‖<L then C*‖J none v x‖^2 else 0)+
        (if ‖x‖<R then mol.potential x*‖J none v x‖^2 else 0) := by
  obtain ⟨β,η,c,M,hβ,hη,hc,hc1,hcT,hc2,hM,hbflat,hMd,hprofile,hplateau⟩ :=
    continuumFredholmPhase_exists θ hθ R A θend α T hT hR hRA hleft hright hτ hα hα'
  obtain ⟨L,hRL,hAL,hL,hsmall⟩ := mol.continuumFredholmPotential_small R A c ρ hR hc hρ hQ
  let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
  let Z := ∑ i,mol.charge i
  let C₀ := ∑ i,6*mol.charge i*‖mol.position i‖
  let C₁ := (1+T)*(Z/R+C₀/R^2+‖E‖)
  let a := min (c/4) (c*ρ/2)
  let C := M^2/(4*c)+C₁+a
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have hac : a≤c/4 := min_le_left _ _
  have hmass : a≤c*ρ/2 := min_le_right _ _
  have hZ : 0≤Z := Finset.sum_nonneg (fun i _ => (mol.charge_pos i).le)
  have hC₀ : 0≤C₀ := Finset.sum_nonneg (fun i _ => by have hh := (mol.charge_pos i).le; positivity)
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hE : ‖E‖≤C₁ := by
    unfold C₁
    calc
      ‖E‖ ≤ Z/R+C₀/R^2+‖E‖ := by linarith [div_nonneg hZ hR.le,div_nonneg hC₀ (sq_nonneg R)]
      _ ≤ (1+T)*(Z/R+C₀/R^2+‖E‖) := le_mul_of_one_le_left (by positivity) (by linarith)
  refine ⟨β,L,a,C,M,hβ,hRL,hL,ha,by unfold C; positivity,hM,fun r hr=>(hbflat r hr).1,?_,?_⟩
  · intro r
    exact (abs_sub _ _).trans (hMd r)
  · intro v x hx
    let K := continuumWeightedKineticDensity J (fun _=>0) v x
    let D := continuumWeightedPhysicalDensity J mol R θ (fun r=>r*deriv θ r) (fun _=>0) β E v x
    change a*(K+‖J none v x‖^2)≤D.re+(if ‖x‖<L then C*‖J none v x‖^2 else 0)+
      (if ‖x‖<R then mol.potential x*‖J none v x‖^2 else 0)
    by_cases hIn : ‖x‖<L
    · have hK := continuumInteriorKineticLower_dominates J (fun _=>0) c a hac hc.le v x hx rfl (by simp)
      have hP := continuumWeightedPhysicalDensity_inner_lower J mol θ (fun r=>r*deriv θ r) (fun _=>0) β E R η c M C₁ T v x
        hx hc hη.le hc1 hc2 hT hcT rfl (by simp) (hMd _) (hprofile _)
        (fun hr=>⟨hleft _ hr.le,by rw [continuumDeriv_flat_left θ hθ R 0 ‖x‖ hleft hr.le,mul_zero],
          (hbflat _ hr.le).1,continuumDeriv_flat_left θ hθ R 0 ‖x‖ hleft hr.le,(hbflat _ hr.le).2⟩)
        hC₁ hE (fun hr=>by
          have h := continuumInnerPotentialCoefficient_bound mol x ‖x‖ (θ ‖x‖) (‖x‖*deriv θ ‖x‖) (β ‖x‖) R T E hx rfl hR hr hQ hT (hτ ‖x‖)
          simpa [C₁,Z,C₀] using h)
      rw [abs_of_nonneg (continuumPotential_nonneg mol x)] at hP
      change a*K≤_ at hK
      change _-(M^2/(4*c)+C₁+if ‖x‖<R then mol.potential x else 0)*‖J none v x‖^2≤D.re at hP
      rw [ite_eq_left hIn]
      unfold C
      by_cases hR' : ‖x‖<R
      · rw [ite_eq_left hR'] at hP ⊢
        nlinarith only [hK,hP]
      · rw [ite_eq_right hR'] at hP ⊢
        nlinarith only [hK,hP]
    · have hr : L≤‖x‖ := le_of_not_gt hIn
      have hR' : R≤‖x‖ := hRL.trans hr
      obtain ⟨hθe,hθd,hβe,hβd⟩ := hplateau _ (hAL.trans hr)
      have hβRange := hprofile ‖x‖
      have hβlow : -Real.pi/2+2*η≤(2*θend+α-Real.pi)/2 := by
        rcases hβRange with ⟨h0,_⟩|⟨_,hl,_⟩
        · rw [hβe] at h0
          linarith [hα']
        · rwa [hβe] at hl
      have hβhigh : (2*θend+α-Real.pi)/2≤0 := by linarith
      have hh := continuumFredholmExteriorLower mol ‖x‖ θend α ρ η c
        (continuumDirection x) (fun i=>J i v x) (norm_pos_iff.mpr hx) (continuumDirection_sum_sq x hx)
        hρ hη.le hc hc1 hc2 hβlow hβhigh (hsmall _ hr θend _ (continuumDirection_norm x hx))
      dsimp only at hh
      have hD : D.re=(mol.continuumContourDensity ‖x‖ θend 0 (continuumDirection x) E
          (continuumWeightedTestJet 1 θend ((2*θend+α-Real.pi)/2) 0 0 0 (continuumDirection x) (fun i=>J i v x)) (fun i=>J i v x)).re := by
        unfold D continuumWeightedPhysicalDensity Molecule.continuumReducedPhysicalDensity
        rw [ite_eq_left hR',hθe,hθd,hβe,hβd]
        simp [hθd]
      rw [ite_eq_right hIn,ite_eq_right (not_lt.mpr hR'),add_zero,add_zero,hD]
      have hA := continuumWeightedAngularSq_nonneg ‖x‖ 1 (continuumDirection x) (fun i=>J i v x) (continuumDirection_sum_sq x hx)
      have hA' : 0≤continuumWeightedAngularSq ‖x‖ 1 (continuumDirection x) (fun i=>J i v x)/‖x‖^2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right hac (sq_nonneg ‖continuumWeightedReducedDerivative 1 ‖x‖ 0 (continuumDirection x) (fun i=>J i v x)‖)
      have h2 := mul_le_mul_of_nonneg_right (show a≤c/2 by linarith) hA'
      have h3 := mul_le_mul_of_nonneg_right hmass (sq_nonneg ‖J none v x‖)
      unfold K continuumWeightedKineticDensity
      simp only [Real.exp_zero,deriv_const]
      rw [show continuumWeightedAngularSq ‖x‖ 1 (continuumDirection x) (fun i=>J i v x)/(2*‖x‖^2)=
        continuumWeightedAngularSq ‖x‖ 1 (continuumDirection x) (fun i=>J i v x)/‖x‖^2/2 by ring] at hh
      nlinarith only [h1,h2,h3,hh]

end MolecularGround
