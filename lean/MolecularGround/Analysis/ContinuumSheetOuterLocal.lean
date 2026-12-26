module
public import MolecularGround.Analysis.ContinuumSheetPolarBack
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1200000 in
theorem Molecule.ContinuumThresholdSheetData.ball_outer_local
    {mol : Molecule} {W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2} {R : ℝ}
    {hR : 1 ≤ R} {hQ : ∀ i,4*‖mol.position i‖+1 ≤ R}
    (P : mol.ContinuumThresholdSheetData W R hR hQ) (hLC : LocalCompactness)
    (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R) :
    ∃ K C D : ℝ, 1 < K ∧ 0 < C ∧ 0 < D ∧
    ∀ (p : Fin 4 → ContinuumSheetProfile R) (L : ℝ) (hFlat : ∀ j r,r < L → (p j).θ r=0)
    (g : ContinuumL2) (hg : ∀ᵐ x : R3,R ≤ ‖x‖ → g x=0) (z : ℂ),
      z∈continuumSheetBallDomain p mol W (zero_lt_one.trans_le hR) hQ →
      Real.exp z.re ≤ P.κ → Real.exp z.re*(P.S₀*K^2*(Real.exp P.w)^2) ≤ P.ε₁ →
      -Real.pi-P.δ ≤ z.im → z.im ≤ Real.pi-12*P.η →
      ∀ ρ : ℝ, K ≤ ρ → 2*K*R ≤ ρ →
      ∃ l u : ℝ, ρ/2 ≤ l ∧ l < ρ ∧ ρ < u ∧ u ≤ 2*ρ ∧
      let Z := 1+Real.sqrt ρ+Real.sqrt (Real.exp z.re)*ρ
      ∀ᵐ x : R3, ‖x‖∈Ioc l u → ‖x‖ < L →
        ‖continuumSheetBallValue p mol W (zero_lt_one.trans_le hR) hQ g L z x‖ ≤
          C*Z^2*Real.exp (C*Real.pi*Z)*Real.sqrt (K*ρ)*D*‖g‖ := by
  obtain ⟨K,C,D,hK,hC,hD,hMoving⟩ := P.moving_real_bound hLC Cpot hCpot hW hWkin hN
  refine ⟨K,C,D,hK,hC,hD,?_⟩
  intro p L hFlat g hg z hz he hsmall hlo hhi ρ hρ hρR
  have hRp := zero_lt_one.trans_le hR
  have hρp := (zero_lt_one.trans hK).trans_le hρ
  obtain ⟨j,hj,hj'⟩ := continuumThresholdGridAngle_cover P.η P.δ z.im P.hη P.hδ P.hδ' hlo hhi
  let a := continuumThresholdGridAngle P.η P.δ j
  obtain ⟨ha,ha'⟩ := continuumThresholdGridAngle_range P.η P.δ P.hη P.hδ j (Nat.le_of_lt_succ j.isLt)
  have hgBall : ∀ᵐ x : R3,x∉ball (0:R3) R → g x=0 := by
    filter_upwards [hg] with x hx h
    exact hx (by simpa [mem_ball,dist_zero_right,not_lt] using h)
  have hgR : ∀ᵐ x : R3,R < ‖x‖ → g x=0 := by
    filter_upwards [hg] with x hx hr
    exact hx hr.le
  obtain ⟨θ,T,B,A,l,u,hT,hB,hθ,hτ,hRA,hθB,hRange,hLeft,hRight,hl,hlρ,hρu,hReal,hUnit,hBound⟩ :=
    hMoving j (Real.exp z.re) z.im ρ (Real.exp_pos _) he hsmall hρ hρR hj hj' g hgBall
  let q : ContinuumSheetProfile R := ⟨θ,A,a,B,T,hRA,by linarith [P.hη],by linarith [P.hδ',Real.pi_pos],
    hB,hT,hθ,hRange,hθB,hτ,hLeft,hRight⟩
  have hq₀ : 0 < 2*q.a+z.im := by change 0<2*a+z.im;linarith [P.hη]
  have hq₁ : 2*q.a+z.im < Real.pi := by change 2*a+z.im<Real.pi;linarith [P.hη]
  have hAgree := (continuumSheetBallValue_agrees p q mol hLC W Cpot hCpot hW hWkin hRp hN g hgR L hFlat z hq₀ hq₁ hz).2
  let Z := 1+Real.sqrt ρ+Real.sqrt (Real.exp z.re)*ρ
  let M := C*Z^2*Real.exp (C*Real.pi*Z)*Real.sqrt (K*ρ)*D*‖g‖
  let Q := fun x : R3=>‖q.solution mol W hRp hQ g (Complex.exp z) x‖≤M
  have hEqS := continuumSlopeWeightedSource_eq_inner θ hθ R T hT hτ hLeft g hgR
  rw [hEqS,←continuumSheetExp_decompose] at hBound
  have hBound' : ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict (Ioc l u),
      Q (r • (w:R3)) := hBound
  have hMeas : MeasurableSet {p : ContinuumSphere × ℝ | Q (p.2 • (p.1:R3))} :=
    measurableSet_le (((Lp.stronglyMeasurable (q.solution mol W hRp hQ g (Complex.exp z))).measurable.comp
      (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst))).norm) measurable_const
  have hBack := continuumLens_ae_cartesian_restrict Q (Ioc l u) measurableSet_Ioc (fun r hr=>hl.trans hr.1) hMeas hBound'
  let l' := max l (ρ/2)
  let u' := min u (2*ρ)
  refine ⟨l',u',le_max_right _ _,max_lt hlρ (by linarith),lt_min hρu (by linarith),min_le_right _ _,?_⟩
  filter_upwards [hBack,hAgree] with x hx ha hmem hL
  have hmem' : ‖x‖∈Ioc l u := ⟨(le_max_left l (ρ/2)).trans_lt hmem.1,hmem.2.trans (min_le_left _ _)⟩
  have hθ0 : q.θ ‖x‖=0 := hReal _ ⟨hmem'.1.le,hmem'.2⟩
  rw [ha hL hθ0]
  exact hx hmem'

end MolecularGround
