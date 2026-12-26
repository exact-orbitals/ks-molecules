module
public import MolecularGround.Analysis.ContinuumWeightedInteriorForm
public import MolecularGround.Analysis.QuantitativeInteriorCutoff
open MeasureTheory Set Filter
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumDeriv_flat_left (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R a r : ℝ) (hflat : ∀ s≤R,θ s=a) (hr : r≤R) : deriv θ r=0 := by
  have hU := uniqueDiffOn_Iic R r hr
  have hD : HasDerivWithinAt θ 0 (Iic R) r :=
    (hasDerivWithinAt_const r (Iic R) a).congr (fun t ht=>hflat t ht) (hflat r hr)
  have hD' : HasDerivWithinAt θ (deriv θ r) (Iic R) r :=
    (hθ.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt
  exact (hD'.derivWithin hU).symm.trans (hD.derivWithin hU)

theorem continuumDeriv_flat_right (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R a r : ℝ) (hflat : ∀ s≥R,θ s=a) (hr : R≤r) : deriv θ r=0 := by
  have hU := uniqueDiffOn_Ici R r hr
  have hD : HasDerivWithinAt θ 0 (Ici R) r :=
    (hasDerivWithinAt_const r (Ici R) a).congr (fun t ht=>hflat t ht) (hflat r hr)
  have hD' : HasDerivWithinAt θ (deriv θ r) (Ici R) r :=
    (hθ.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt
  exact (hD'.derivWithin hU).symm.trans (hD.derivWithin hU)

theorem continuumDeriv_bounded_flat (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R A a b : ℝ) (hRA : R≤A) (hleft : ∀ r≤R,θ r=a) (hright : ∀ r≥A,θ r=b) :
    ∃ M≥0,∀ r,|deriv θ r|≤M := by
  have hcd : Continuous (fun r=>|deriv θ r|) := (hθ.continuous_deriv (by simp)).abs
  obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨R,le_rfl,hRA⟩ hcd.continuousOn
  refine ⟨|deriv θ p|,abs_nonneg _,?_⟩
  intro r
  by_cases hl : r≤R
  · rw [continuumDeriv_flat_left θ hθ R a r hleft hl,abs_zero]; positivity
  by_cases hh : A≤r
  · rw [continuumDeriv_flat_right θ hθ A b r hright hh,abs_zero]; positivity
  exact hmax ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hh).le⟩

/-- The testing phase turns only after the geometric angle has become
constant, using the fixed lifted energy argument. -/
theorem continuumFredholmPhase_exists (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R A θend α T : ℝ) (hT : 0≤T) (hR : 0<R) (hRA : R≤A)
    (hleft : ∀ r≤R,θ r=0) (hright : ∀ r≥A,θ r=θend)
    (hτ : ∀ r, |r*deriv θ r|≤T)
    (hα : 0<2*θend+α) (hα' : 2*θend+α<Real.pi) :
    ∃ β : ℝ→ℝ, ∃ η c M : ℝ,
      ContDiff ℝ ∞ β ∧ 0<η ∧ 0<c ∧ c≤1/2 ∧ c≤1/(1+T^2) ∧ c≤Real.sin (2*η) ∧ 0≤M ∧
      (∀ r≤R,β r=0 ∧ deriv β r=0) ∧
      (∀ r,|deriv θ r|+|deriv β r|≤M) ∧
      (∀ r,(β r=0 ∧ |r*deriv θ r|≤T) ∨
        (r*deriv θ r=0 ∧ -Real.pi/2+2*η≤β r ∧ β r≤0)) ∧
      (∀ r≥A+1,θ r=θend ∧ deriv θ r=0 ∧ β r=(2*θend+α-Real.pi)/2 ∧ deriv β r=0) := by
  let βend := (2*θend+α-Real.pi)/2
  let β := fun r : ℝ=>βend*Real.smoothTransition (r-A)
  let η := (2*θend+α)/8
  let c := min (1/2:ℝ) (min (1/(1+T^2)) (Real.sin (2*η)))
  have hβend : βend≤0 := by unfold βend;linarith
  have hη : 0<η := by unfold η;positivity
  have hc : 0<c := by
    unfold c
    apply lt_min (by norm_num)
    apply lt_min (by positivity)
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    unfold η
    linarith
  have hβ : ContDiff ℝ ∞ β := contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hbLeft : ∀ r≤A,β r=0 := by
    intro r hr
    unfold β
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr),mul_zero]
  have hbRight : ∀ r≥A+1,β r=βend := by
    intro r hr
    unfold β
    rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  obtain ⟨Mθ,hMθ,hMdθ⟩ := continuumDeriv_bounded_flat θ hθ R A 0 θend hRA hleft hright
  obtain ⟨Mβ,hMβ,hMdβ⟩ := continuumDeriv_bounded_flat β hβ A (A+1) 0 βend (by linarith) hbLeft hbRight
  refine ⟨β,η,c,Mθ+Mβ,hβ,hη,hc,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),by positivity,?_,?_,?_,?_⟩
  · intro r hr
    exact ⟨hbLeft r (hr.trans hRA),continuumDeriv_flat_left β hβ A 0 r hbLeft (hr.trans hRA)⟩
  · intro r
    exact add_le_add (hMdθ r) (hMdβ r)
  · intro r
    by_cases hr : r≤A
    · exact Or.inl ⟨hbLeft r hr,hτ r⟩
    · have hr' : A≤r := (lt_of_not_ge hr).le
      have hbr : βend≤β r ∧ β r≤0 := by
        unfold β
        exact ⟨by simpa using mul_le_mul_of_nonpos_left (Real.smoothTransition.le_one (r-A)) hβend,
          mul_nonpos_of_nonpos_of_nonneg hβend (Real.smoothTransition.nonneg _)⟩
      exact Or.inr ⟨by rw [continuumDeriv_flat_right θ hθ A θend r hright hr',mul_zero],
        (show -Real.pi/2+2*η≤βend by unfold η βend;linarith).trans hbr.1,hbr.2⟩
  · intro r hr
    have ha : A≤r := by linarith
    exact ⟨hright r ha,continuumDeriv_flat_right θ hθ A θend r hright ha,hbRight r hr,
      continuumDeriv_flat_right β hβ (A+1) βend r hbRight hr⟩

end MolecularGround
