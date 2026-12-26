module
public import MolecularGround.Analysis.ContinuumEdgePlateauMemLp
public import MolecularGround.Analysis.ContinuumSheetProfile
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
theorem Molecule.continuumEdgeLens_profile_transport (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R K : ℝ) (hR : 0<R) (hK : 1<K) (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1)≤ R)
    (hQ : ∀ i,4*‖mol.position i‖+1≤ R)
    (p : ContinuumSheetProfile R) (e γ ρ α s l u t : ℝ) (he : 0<e)
    (hγ : 0<2*p.a+γ) (hγ' : 2*p.a+γ<Real.pi)
    (hρ : K≤ρ) (hα : 0≤α) (hαπ : α≤Real.pi)
    (hRK : R≤ρ/K) (hsK : ρ/K<s) (htK : t<K*ρ)
    (hs : ρ/2<s) (hst₀ : s<l) (hst₁ : l≤u) (hst₂ : u<t) (ht : t<2*ρ)
    (hflat : ∀ r∈Ioo (ρ/K) (K*ρ),p.θ r=α ∧ r*deriv p.θ r=0)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,x∈continuumAnnulus (ρ/K) (K*ρ) → g x=0) :
    let E := (e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)
    IsUnit (p.operator mol W hR hQ E) →
    ∃ p' : ContinuumSheetProfile R,p'.a=p.a ∧
      (∀ r∈Icc l u,p'.θ r=0) ∧ IsUnit (p'.operator mol W hR hQ E) ∧
      ∀ (v : R3→ℂ) (ε : ℝ) (F : ContinuumSphere→ℂ→ℂ),
        ContinuumEdgeTraceData ρ (-α)
          (p.solution mol W hR hQ (continuumSlopeWeightedSource p.θ p.smooth p.T p.hT p.slope_bound g) E) v ε F →
        (∃ N : ℝ,0≤N ∧ ∀ w z,z∈continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) (-α) → ‖F w z‖≤N) →
        let y := p'.solution mol W hR hQ (continuumSlopeWeightedSource p'.θ p'.smooth p'.T p'.hT p'.slope_bound g) E
        ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure,∀ᵐ r ∂volume.restrict (Ioc s t),
          y (r • (w:R3))=continuumLensValue p'.θ α (F w) r := by
  intro E hUnit
  have hβ : |-α| ≤ Real.pi := by rw [abs_neg,abs_of_nonneg hα];exact hαπ
  obtain ⟨T,B,hT,hB,hθ,hτ,hB₁,hleft,hright,hreal,hU,hTr⟩ :=
    mol.continuumEdgeLens_admissible_transport K hK hLC W Cpot hCpot hW hWkin p.θ p.smooth R p.T p.B p.A p.a hR p.hT p.hB
      p.hRA p.angle_bound p.slope_bound p.left p.right hN e γ ρ α (-α) s l u t he hγ hγ' hρ hβ hRK hsK htK hs
      hst₀ hst₁ hst₂ ht hflat g hg hUnit
  let θ' := continuumLensProfile p.θ (-α) s l u t
  have hRange (r : ℝ) : 0≤θ' r ∧ θ' r≤p.a := by
    by_cases hr : r∈Ioc s t
    · have hθr : p.θ r=α := (hflat r ⟨hsK.trans hr.1,hr.2.trans_lt htK⟩).1
      obtain ⟨h₁,h₂⟩ := continuumLensBump_range s l u t r
      have hαa := (p.range r).2
      rw [hθr] at hαa
      change 0≤p.θ r+(-α)*continuumLensBump s l u t r ∧ p.θ r+(-α)*continuumLensBump s l u t r≤p.a
      rw [hθr]
      constructor <;> nlinarith [mul_nonneg hα h₁,mul_le_of_le_one_right hα h₂]
    · change 0≤continuumLensProfile p.θ (-α) s l u t r ∧ continuumLensProfile p.θ (-α) s l u t r≤p.a
      rw [continuumLensProfile_outside p.θ (-α) s l u t hst₀ hst₂ r hr]
      exact p.range r
  let p' : ContinuumSheetProfile R :=
    ⟨θ',max p.A t,p.a,B,T,p.hRA.trans (le_max_left _ _),p.ha,p.haπ,hB,hT,hθ,hRange,hB₁,hτ,hleft,hright⟩
  refine ⟨p',rfl,fun r hr=> (hreal r hr).trans (add_neg_cancel α),hU,?_⟩
  exact hTr

end MolecularGround
