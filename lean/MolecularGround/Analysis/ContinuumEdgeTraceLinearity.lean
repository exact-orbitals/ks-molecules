module
public import MolecularGround.Analysis.ContinuumEdgeLensLinearity
open MeasureTheory Filter Set Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumEdgeTrace_linear (lo hi ε₁ ε₂ ε₃ : ℝ)
    (hlo : 0≤lo) (hε₁ : 0<ε₁) (hε₂ : 0<ε₂) (hε₃ : 0<ε₃)
    (u₁ u₂ u₃ v₁ v₂ v₃ : R3→ℂ)
    (hu : u₃=ᵐ[volume] fun x=>u₁ x-u₂ x)
    (hv₁ : ContinuousOn v₁ (continuumAnnulus lo hi))
    (hv₂ : ContinuousOn v₂ (continuumAnnulus lo hi))
    (hv₃ : ContinuousOn v₃ (continuumAnnulus lo hi))
    (hLocal₁ : ∀ y∈continuumAnnulus lo hi,∀ᵐ x,x∈ball y (ε₁*‖y‖) → u₁ x=v₁ x)
    (hLocal₂ : ∀ y∈continuumAnnulus lo hi,∀ᵐ x,x∈ball y (ε₂*‖y‖) → u₂ x=v₂ x)
    (hLocal₃ : ∀ y∈continuumAnnulus lo hi,∀ᵐ x,x∈ball y (ε₃*‖y‖) → u₃ x=v₃ x) :
    EqOn v₃ (fun x=>v₁ x-v₂ x) (continuumAnnulus lo hi) := by
  intro y hy
  let Ω := continuumAnnulus lo hi
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hypos : 0<‖y‖ := hlo.trans_lt hy.1
  let U := Ω∩(ball y (ε₁*‖y‖)∩ball y (ε₂*‖y‖)∩ball y (ε₃*‖y‖))
  have hU : IsOpen U := hΩ.inter ((isOpen_ball.inter isOpen_ball).inter isOpen_ball)
  have hyU : y∈U := ⟨hy,⟨mem_ball_self (by positivity),mem_ball_self (by positivity)⟩,mem_ball_self (by positivity)⟩
  have hSub : U⊆Ω := inter_subset_left
  have hEq : EqOn v₃ (fun x=>v₁ x-v₂ x) U := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) (U:=U) _ hU (hv₃.mono hSub) ((hv₁.sub hv₂).mono hSub)
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [hu,hLocal₁ y hy,hLocal₂ y hy,hLocal₃ y hy] with x hx h1 h2 h3 hxU
    rw [←h3 hxU.2.2,hx,h1 hxU.2.1.1,h2 hxU.2.1.2]
    rfl
  exact hEq hyU

theorem continuumEdgeLens_linear (ρ β : ℝ) (hρ : 0<ρ)
    (ε₁ ε₂ ε₃ : ℝ) (hε₁ : 0<ε₁) (hε₂ : 0<ε₂) (hε₃ : 0<ε₃)
    (u₁ u₂ u₃ v₁ v₂ v₃ : R3→ℂ)
    (hu : u₃=ᵐ[volume] fun x=>u₁ x-u₂ x)
    (hv₁ : ContinuousOn v₁ (continuumAnnulus (ρ/2) (2*ρ)))
    (hv₂ : ContinuousOn v₂ (continuumAnnulus (ρ/2) (2*ρ)))
    (hv₃ : ContinuousOn v₃ (continuumAnnulus (ρ/2) (2*ρ)))
    (hLocal₁ : ∀ y∈continuumAnnulus (ρ/2) (2*ρ),∀ᵐ x,x∈ball y (ε₁*‖y‖) → u₁ x=v₁ x)
    (hLocal₂ : ∀ y∈continuumAnnulus (ρ/2) (2*ρ),∀ᵐ x,x∈ball y (ε₂*‖y‖) → u₂ x=v₂ x)
    (hLocal₃ : ∀ y∈continuumAnnulus (ρ/2) (2*ρ),∀ᵐ x,x∈ball y (ε₃*‖y‖) → u₃ x=v₃ x)
    (F₁ F₂ F₃ : ContinuumSphere→ℂ→ℂ)
    (hF₁ : ∀ ω,AnalyticOnNhd ℂ (F₁ ω) (continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β))
    (hF₂ : ∀ ω,AnalyticOnNhd ℂ (F₂ ω) (continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β))
    (hF₃ : ∀ ω,AnalyticOnNhd ℂ (F₃ ω) (continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β))
    (hR₁ : ∀ (ω : ContinuumSphere) (t : ℝ),Real.log (ρ/2)<t → t<Real.log (2*ρ) → F₁ ω t=v₁ (Real.exp t • (ω:R3)))
    (hR₂ : ∀ (ω : ContinuumSphere) (t : ℝ),Real.log (ρ/2)<t → t<Real.log (2*ρ) → F₂ ω t=v₂ (Real.exp t • (ω:R3)))
    (hR₃ : ∀ (ω : ContinuumSphere) (t : ℝ),Real.log (ρ/2)<t → t<Real.log (2*ρ) → F₃ ω t=v₃ (Real.exp t • (ω:R3))) :
    ∀ ω,EqOn (F₃ ω) (fun z=>F₁ ω z-F₂ ω z) (continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β) := by
  have hEq := continuumEdgeTrace_linear (ρ/2) (2*ρ) ε₁ ε₂ ε₃ (by positivity) hε₁ hε₂ hε₃ u₁ u₂ u₃ v₁ v₂ v₃ hu hv₁ hv₂ hv₃ hLocal₁ hLocal₂ hLocal₃
  intro ω
  apply continuumLogSector_linear_identity _ _ β (Real.log_lt_log (by positivity) (by linarith))
    (F₁ ω) (F₂ ω) (F₃ ω) (hF₁ ω) (hF₂ ω) (hF₃ ω)
  intro t ht₁ ht₂
  rw [hR₁ ω t ht₁ ht₂,hR₂ ω t ht₁ ht₂,hR₃ ω t ht₁ ht₂]
  apply hEq
  have hnorm : ‖Real.exp t • (ω:R3)‖=Real.exp t := by
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _),show ‖(ω:R3)‖=1 by simp,mul_one]
  change ρ/2<‖Real.exp t • (ω:R3)‖ ∧ ‖Real.exp t • (ω:R3)‖<2*ρ
  rw [hnorm]
  exact ⟨(Real.exp_log (by positivity : 0<ρ/2)).symm.trans_lt (Real.exp_lt_exp.mpr ht₁),
    (Real.exp_lt_exp.mpr ht₂).trans_eq (Real.exp_log (by positivity))⟩

end MolecularGround
