module
public import MolecularGround.Analysis.ContinuumEdgeLensSheetProfile
public import MolecularGround.Analysis.ContinuumMovingPlateauCoverage
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1600000 in
theorem continuumEdgePairedLens :
    ∃ K : ℝ,1<K ∧ ∀ mol : Molecule,∃ C : ℝ,0<C ∧
    ∀ (_hLC : LocalCompactness) (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (_hCpot : 0≤Cpot)
    (_hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (_hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R : ℝ) (hR : 0<R) (_hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1)≤ R)
    (hQ : ∀ i,4*‖mol.position i‖+1≤ R)
    (p q : ContinuumSheetProfile R) (e γ γ' ρ α : ℝ) (_he : 0<e)
    (_hγ : 0<2*p.a+γ) (_hγ' : 2*p.a+γ<Real.pi)
    (_hγq : 0<2*q.a+γ') (_hγq' : 2*q.a+γ'<Real.pi)
    (_hE : (e:ℂ)*Complex.exp ((γ':ℂ)*Complex.I)=(e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I))
    (_hρ : K≤ρ) (_hα : 0≤α) (_hαπ : α≤Real.pi) (_hRK : 2*R≤ρ/K)
    (_hpflat : ∀ r∈Ioo (ρ/K) (K*ρ),p.θ r=α ∧ r*deriv p.θ r=0)
    (_hqflat : ∀ r∈Ioo (ρ/K) (K*ρ),q.θ r=α ∧ r*deriv q.θ r=0)
    (g : ContinuumL2) (_hg : ∀ᵐ x : R3,R≤‖x‖ → g x=0),
    let E := (e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)
    IsUnit (p.operator mol W hR hQ E) → IsUnit (q.operator mol W hR hQ E) →
    let U (p : ContinuumSheetProfile R) := p.solution mol W hR hQ (continuumSlopeWeightedSource p.θ p.smooth p.T p.hT p.slope_bound g) E
    ∃ (p' q' : ContinuumSheetProfile R) (l u : ℝ),
      p'.a=p.a ∧ q'.a=q.a ∧ ρ/2<l ∧ l<ρ ∧ ρ<u ∧ u<2*ρ ∧
      (∀ r∈Icc l u,p'.θ r=0 ∧ q'.θ r=0) ∧
      IsUnit (p'.operator mol W hR hQ E) ∧ IsUnit (q'.operator mol W hR hQ E) ∧
      let D := 1+Real.sqrt ρ+Real.sqrt ‖E‖*ρ
      ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure,∀ᵐ r ∂volume.restrict (Ioc l u),
        ‖U p' (r • (w:R3))-U q' (r • (w:R3))‖≤
          C*D^2*Real.exp (C*α*D)*l2NormOn (continuumAnnulus (ρ/K) (K*ρ)) (fun x=>U p x-U q x) := by
  obtain ⟨K,hK,hDiff⟩ := continuumEdgeDifferenceContinuation
  refine ⟨K,hK,fun mol=>?_⟩
  obtain ⟨C,hC,hDiff⟩ := hDiff mol
  refine ⟨C,hC,?_⟩
  intro hLC W Cpot hCpot hW hWkin R hR hN hQ p q e γ γ' ρ α he hγ hγ' hγq hγq' hE hρ hα hαπ hRK hpflat hqflat g hg E hp hq U
  have hρp : 0<ρ := (zero_lt_one.trans hK).trans_le hρ
  let Ω := continuumAnnulus (ρ/K) (K*ρ)
  have hΩ : MeasurableSet Ω := (continuumAnnulus_open _ _).measurableSet
  have hΩR (x : R3) (hx : x∈Ω) : R≤‖x‖ := (by linarith [hRK] : R≤ρ/K).trans hx.1.le
  have hgΩ : ∀ᵐ x : R3,x∈Ω → g x=0 := by
    filter_upwards [hg] with x hx hxΩ
    exact hx (hΩR x hxΩ)
  have hQρ (i) : 2*(4*‖mol.position i‖+1)≤ρ/K :=
    (mul_le_mul_of_nonneg_left (hQ i) (by norm_num)).trans hRK
  have hpw := mol.continuumContour_lens_plateau_weak W hW p.θ p.smooth E R p.T hR p.hT hQ p.slope_bound α Ω
    (fun x hx=>⟨hΩR x hx,hpflat _ hx⟩) g hgΩ hp
  have hqw := mol.continuumContour_lens_plateau_weak W hW q.θ q.smooth E R q.T hR q.hT hQ q.slope_bound α Ω
    (fun x hx=>⟨hΩR x hx,hqflat _ hx⟩) g hgΩ hq
  have hpM := mol.continuumPlateauCoefficient_memLp_exterior α E Ω R hR hΩR hQ hΩ (U p) ((Lp.memLp _).restrict Ω)
  have hqM := mol.continuumPlateauCoefficient_memLp_exterior α E Ω R hR hΩR hQ hΩ (U q) ((Lp.memLp _).restrict Ω)
  have hβ : |-α|≤Real.pi := by rw [abs_neg,abs_of_nonneg hα];exact hαπ
  obtain ⟨v₁,v₂,ε₁,ε₂,F₁,F₂,hTrace₁,hTrace₂,hB₁,hB₂,hBdiff⟩ :=
    hDiff ρ α (-α) E hρ hβ hQρ (U p) (U q) (Lp.memLp _) (Lp.memLp _) hpM hqM hpw hqw
  obtain ⟨s,l,u,t,hsK,htK,hs,hsl,hlρ,hρu,hut,ht⟩ := continuumLensInterval_exists K ρ hK hρp
  obtain ⟨p',hp'a,hp'real,hp'U,hp'tr⟩ :=
    mol.continuumEdgeLens_profile_transport hLC W Cpot hCpot hW hWkin R K hR hK hN hQ p e γ ρ α s l u t he hγ hγ'
      hρ hα hαπ (by linarith) hsK htK hs hsl (hlρ.trans hρu).le hut ht hpflat g hgΩ hp
  have hq' : IsUnit (q.operator mol W hR hQ ((e:ℂ)*Complex.exp ((γ':ℂ)*Complex.I))) := hE.symm ▸ hq
  have hqEx := mol.continuumEdgeLens_profile_transport hLC W Cpot hCpot hW hWkin R K hR hK hN hQ q e γ' ρ α s l u t he hγq hγq'
      hρ hα hαπ (by linarith) hsK htK hs hsl (hlρ.trans hρu).le hut ht hqflat g hgΩ hq'
  dsimp only at hqEx
  rw [hE] at hqEx
  obtain ⟨q',hq'a,hq'real,hq'U,hq'tr⟩ := hqEx
  let D := 1+Real.sqrt ρ+Real.sqrt ‖E‖*ρ
  have hp'AE := hp'tr v₁ ε₁ F₁ hTrace₁ ⟨C*D^2*Real.exp (C*|-α| *D)*l2NormOn Ω (U p),mul_nonneg (by positivity) (l2NormOn_nonneg _ _),hB₁⟩
  have hq'AE := hq'tr v₂ ε₂ F₂ hTrace₂ ⟨C*D^2*Real.exp (C*|-α| *D)*l2NormOn Ω (U q),mul_nonneg (by positivity) (l2NormOn_nonneg _ _),hB₂⟩
  refine ⟨p',q',l,u,hp'a,hq'a,hs.trans hsl,hlρ,hρu,hut.trans ht,fun r hr=>⟨hp'real r hr,hq'real r hr⟩,hp'U,hq'U,?_⟩
  intro D'
  have hsub : Ioc l u⊆Ioc s t := fun _ hr=>⟨hsl.trans hr.1,hr.2.trans hut.le⟩
  filter_upwards [hp'AE,hq'AE] with w hpw hqw
  filter_upwards [hpw.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
    hqw.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
    ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=l) (b:=u))] with r hpr hqr hr
  change U p' (r • (w:R3))=continuumLensValue p'.θ α (F₁ w) r at hpr
  change U q' (r • (w:R3))=continuumLensValue q'.θ α (F₂ w) r at hqr
  rw [hpr,hqr]
  have hrI : r∈Icc l u := ⟨hr.1.le,hr.2⟩
  have hpzero := hp'real r hrI
  have hqzero := hq'real r hrI
  unfold continuumLensValue continuumLensLogPoint
  rw [hpzero,hqzero,←mul_sub,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have hrp : 0<r := (by linarith [hs,hsl] : 0<l).trans hr.1
  have hz : (Real.log r:ℂ)+((0-α:ℝ):ℂ)*Complex.I∈continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) (-α) := by
    unfold continuumLogSector
    simp only [mem_ofPred_eq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,zero_add,mul_one,zero_sub]
    exact ⟨Real.log_lt_log (by positivity) (hs.trans (hsl.trans hr.1)),
      Real.log_lt_log hrp (hr.2.trans_lt (hut.trans ht)),min_le_right _ _,le_max_right _ _⟩
  have hh := hBdiff w _ hz
  rw [abs_neg,abs_of_nonneg hα] at hh
  exact hh

end MolecularGround
