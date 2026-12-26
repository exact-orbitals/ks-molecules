module
public import MolecularGround.Analysis.ContinuumEdgeLensTransport
public import MolecularGround.Analysis.ContinuumLensProfile
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1200000 in
theorem Molecule.continuumEdgeLens_admissible_transport (mol : Molecule) (K : ℝ) (hK : 1<K)
    (hLC : LocalCompactness) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2)
    (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (R T B A θend : ℝ)
    (hR : 0 < R) (hT : 0 ≤ T) (hB : 0 ≤ B) (hRA : R ≤ A)
    (hθB : ∀ r,|θ r| ≤ B) (hτ : ∀ r,|r*deriv θ r| ≤ T)
    (hleft : ∀ r ≤ R,θ r=0) (hright : ∀ r ≥ A,θ r=θend)
    (hN : ∀ i, Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R)
    (e γ ρ α β s l u t : ℝ) (he : 0 < e)
    (hγ : 0 < 2*θend+γ) (hγ' : 2*θend+γ < Real.pi)
    (hρ : K ≤ ρ) (hβ : |β| ≤ Real.pi)
    (hRK : R ≤ ρ/K) (hsK : ρ/K < s) (htK : t < K*ρ)
    (hs : ρ/2 < s) (hst₀ : s < l) (hst₁ : l ≤ u) (hst₂ : u < t) (ht : t < 2*ρ)
    (hflat : ∀ r∈Ioo (ρ/K) (K*ρ), θ r=α ∧ r*deriv θ r=0)
    (g : ContinuumL2) :
    let Ω := continuumAnnulus (ρ/K) (K*ρ)
    (∀ᵐ x : R3,x ∈ Ω → g x=0) →
    let E := (e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)
    let hQ : ∀ i,4*‖mol.position i‖+1 ≤ R := fun i=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN i)
    let A₀ := mol.continuumContourOperator W θ hθ E R T hR hT hQ hτ
    IsUnit A₀ →
    ∃ (T' B' : ℝ) (hT' : 0 ≤ T') (hB' : 0 ≤ B'),
      let θ' := continuumLensProfile θ β s l u t
      ∃ (hθ' : ContDiff ℝ ∞ θ') (hτ' : ∀ r, |r*deriv θ' r| ≤ T'),
      (∀ r,|θ' r| ≤ B') ∧
      (∀ r ≤ R,θ' r=0) ∧ (∀ r ≥ max A t,θ' r=θend) ∧
      (∀ r∈Icc l u,θ' r=α+β) ∧
      let A₁ := mol.continuumContourOperator W θ' hθ' E R T' hR hT' hQ hτ'
      IsUnit A₁ ∧
      let u₀ := continuumL2FormSolution A₀ (continuumSlopeWeightedSource θ hθ T hT hτ g)
      let u₁ := continuumL2FormSolution A₁ (continuumSlopeWeightedSource θ' hθ' T' hT' hτ' g)
      ∀ (v : R3→ℂ) (ε : ℝ) (F : ContinuumSphere→ℂ→ℂ),
        ContinuumEdgeTraceData ρ β u₀ v ε F →
        (∃ N : ℝ,0≤N ∧ ∀ w z,z∈continuumLogSector (Real.log (ρ/2)) (Real.log (2*ρ)) β → ‖F w z‖≤N) →
        ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure,∀ᵐ r ∂volume.restrict (Ioc s t),
          u₁ (r • (w:R3))=continuumLensValue θ' α (F w) r := by
  intro Ω hgΩ E hQ A₀ hA₀
  obtain ⟨M,hM,hMd⟩ := smoothTransition_deriv_bound
  have hsp : 0 < s := (hR.trans_le hRK).trans hsK
  have htp : 0 < t := hsp.trans (hst₀.trans_le hst₁ |>.trans hst₂)
  let θ' := continuumLensProfile θ β s l u t
  let T' := T+|β| *(t*(M/(l-s)+M/(t-u)))
  have hT' : 0 ≤ T' := by unfold T'; positivity
  let B' := 1+T'+B+|β|
  have hB'p : 0 < B' := by unfold B'; positivity
  have hTB' : T' ≤ B' := by unfold B'; linarith [abs_nonneg β]
  have hTle : T ≤ T' := by unfold T'; exact le_add_of_nonneg_right (by positivity)
  have hθ' := continuumLensProfile_smooth θ hθ β s l u t
  obtain ⟨hB₁,hτ'⟩ := continuumLensProfile_bounds θ hθ β s l u t B T M hsp hst₀ hst₁ hst₂ hθB hτ hM hMd
  have hB₀' (r : ℝ) : |θ r| ≤ B' := (hθB r).trans (by unfold B';linarith [abs_nonneg β])
  have hB₁' (r : ℝ) : |θ' r| ≤ B' := (hB₁ r).trans (by unfold B';linarith)
  have hτ₀' (r : ℝ) : |r*deriv θ r| ≤ T' := (hτ r).trans hTle
  have hOutside (r : ℝ) (hr : r∉Ioc s t) : θ r=θ' r := (continuumLensProfile_outside θ β s l u t hst₀ hst₂ r hr).symm
  have hLeft (r : ℝ) (hr : r ≤ R) : θ' r=0 := by
    rw [←hOutside r (fun h=>not_lt_of_ge (hr.trans (hRK.trans hsK.le)) h.1),hleft r hr]
  have hRight (r : ℝ) (hr : r ≥ max A t) : θ' r=θend := by
    unfold θ' continuumLensProfile
    rw [continuumLensBump_right hst₂ ((le_max_right A t).trans hr),mul_zero,add_zero,hright r ((le_max_left A t).trans hr)]
  have hRange (r : ℝ) (hr : r∈Icc s t) :
      ∀ᶠ y in 𝓝 r, min 0 β ≤ θ y-α ∧ θ y-α ≤ max 0 β := by
    have hr' : r∈Ioo (ρ/K) (K*ρ) := ⟨hsK.trans_le hr.1,hr.2.trans_lt htK⟩
    filter_upwards [Ioo_mem_nhds hr'.1 hr'.2] with y hy
    rw [(hflat y hy).1,sub_self]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  have hRange' (r : ℝ) (hr : r∈Icc s t) :
      ∀ᶠ y in 𝓝 r, min 0 β ≤ θ' y-α ∧ θ' y-α ≤ max 0 β := by
    have hr' : r∈Ioo (ρ/K) (K*ρ) := ⟨hsK.trans_le hr.1,hr.2.trans_lt htK⟩
    filter_upwards [Ioo_mem_nhds hr'.1 hr'.2] with y hy
    exact continuumLensProfile_range θ α β s l u t y (hflat y hy).1
  have hAngle (r : ℝ) (_ : r ≥ R) : |θ r-θ' r| < 2*Real.pi := by
    have h := continuumLensBump_range s l u t r
    change |θ r-(θ r+β*continuumLensBump s l u t r)| < 2*Real.pi
    rw [show θ r-(θ r+β*continuumLensBump s l u t r)= -(β*continuumLensBump s l u t r) by ring,abs_neg,abs_mul,abs_of_nonneg h.1]
    exact ((mul_le_of_le_one_right (abs_nonneg β) h.2).trans hβ).trans_lt (by linarith [Real.pi_pos])
  let A' := max A t
  have hRA' := hRA.trans (le_max_left A t)
  let d := 1/(4*B')
  have hd : 0 < d := by unfold d; positivity
  have hdB : d*B' ≤ 1/4 := by unfold d; field_simp; exact le_rfl
  let A₀' := mol.continuumContourOperator W θ hθ E R T' hR hT' hQ hτ₀'
  have hEqA : A₀=A₀' := mol.continuumContourOperator_bound_irrel W hW θ hθ E R T T' hR hT hT' hQ hτ hτ₀'
  have hUnit₀ : IsUnit A₀' := hEqA ▸ hA₀
  have hRight₀ (r : ℝ) (hr : r ≥ A') := hright r ((le_max_left A t).trans hr)
  obtain ⟨hUnit₁,hMat⟩ := mol.continuumContour_matrix_compare hLC W Cpot hCpot hW hWkin θ θ' hθ hθ'
    R A' A' d B' θend θend (Real.pi/2) γ e T' hT' hR hRA' hRA' hd hTB' hdB he hN hleft hLeft hRight₀ hRight
    hB₀' hB₁' hτ₀' hτ' (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hγ hγ' hγ hγ' hUnit₀
  have hg : ∀ᵐ x : R3, continuumMomentRay θ ‖x‖ ≠ continuumMomentRay θ' ‖x‖ → g x=0 := by
    filter_upwards [hgΩ] with x hx hNe
    have hr : ‖x‖∈Ioc s t := by
      by_contra h
      apply hNe
      unfold continuumMomentRay
      rw [hOutside _ h]
    exact hx ⟨hsK.trans hr.1,hr.2.trans_lt htK⟩
  have hp : ∀ x∈Ω, R≤‖x‖ ∧ θ ‖x‖=α ∧ ‖x‖*deriv θ ‖x‖=0 :=
    fun x hx=>⟨hRK.trans hx.1.le,hflat _ hx⟩
  have hst := hst₀.le.trans (hst₁.trans hst₂.le)
  have hθflat (r : ℝ) (hr : r∈Icc s t) := (hflat r ⟨hsK.trans_le hr.1,hr.2.trans_lt htK⟩).1
  have hEqS := continuumSlopeWeightedSource_bound_irrel θ hθ T T' hT hT' hτ hτ₀' g
  refine ⟨T',B',hT',hB'p.le,hθ',hτ',hB₁',hLeft,hRight,?_,hUnit₁,?_⟩
  · intro r hr
    rw [continuumLensProfile_middle θ β s l u t hst₀ hst₂ r hr.1 hr.2,
      hθflat r ⟨hst₀.le.trans hr.1,hr.2.trans hst₂.le⟩]
  have h := mol.continuumEdgeLens_transport W hW θ θ' hθ hθ' B' R T' hR hB'p.le hT' hB₀' hB₁' hτ₀' hτ' hleft hLeft hAngle E hQ
    ρ α β s t ((zero_lt_one.trans hK).trans_le hρ) (hRK.trans hsK.le) hs hst ht hθflat hRange hRange'
    (hOutside s (by simp)) (by unfold θ';rw [continuumLensProfile,continuumLensBump_right hst₂ le_rfl,mul_zero,add_zero])
    hOutside g hg hUnit₀ hUnit₁ hMat
  rw [hEqA,hEqS]
  exact h

end MolecularGround
