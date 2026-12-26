module
public import MolecularGround.Analysis.ContinuumMovingPlateauCoverage
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1400000 in
theorem Molecule.ContinuumThresholdSheetData.moving_real_bound
    {mol : Molecule} {W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2} {R : ℝ}
    {hR : 1 ≤ R} {hQ : ∀ i,4*‖mol.position i‖+1 ≤ R}
    (P : mol.ContinuumThresholdSheetData W R hR hQ) (hLC : LocalCompactness)
    (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2 ≤ Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (hN : ∀ i,Real.exp (1/4)*(4*‖mol.position i‖+1) ≤ R) :
    ∃ K C D : ℝ, 1 < K ∧ 0 < C ∧ 0 < D ∧
    ∀ (j : Fin 4) (e γ ρ : ℝ), 0 < e → e ≤ P.κ →
      e*(P.S₀*K^2*(Real.exp P.w)^2) ≤ P.ε₁ → K ≤ ρ → 2*K*R ≤ ρ →
      let a := continuumThresholdGridAngle P.η P.δ j
      4*P.η ≤ 2*a+γ → 2*a+γ ≤ Real.pi-4*P.η →
      ∀ (g : ContinuumL2), (∀ᵐ x : R3, x∉ball (0:R3) R → g x=0) →
      ∃ (θ : ℝ → ℝ) (T B A l u : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B)
      (hθ : ContDiff ℝ ∞ θ) (hτ : ∀ r,|r*deriv θ r| ≤ T),
      R ≤ A ∧ (∀ r,|θ r| ≤ B) ∧ (∀ r,0 ≤ θ r ∧ θ r ≤ a) ∧ (∀ r ≤ R,θ r=0) ∧ (∀ r ≥ A,θ r=a) ∧
      0 < l ∧ l < ρ ∧ ρ < u ∧ (∀ r∈Icc l u,θ r=0) ∧
      let E := (e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)
      let Aθ := mol.continuumContourOperator W θ hθ E R T (zero_lt_one.trans_le hR) hT hQ hτ
      IsUnit Aθ ∧
      let v := continuumL2FormSolution Aθ (continuumSlopeWeightedSource θ hθ T hT hτ g)
      let Z := 1+Real.sqrt ρ+Real.sqrt e*ρ
      ∀ᵐ w : ContinuumSphere ∂continuumSphereMeasure, ∀ᵐ r ∂volume.restrict (Ioc l u),
        ‖v (r • (w:R3))‖ ≤ C*Z^2*Real.exp (C*Real.pi*Z)*Real.sqrt (K*ρ)*D*‖g‖ := by
  obtain ⟨K,hK,hLens⟩ := continuumContour_admissible_lens_bound
  obtain ⟨C,hC,hLens⟩ := hLens mol
  obtain ⟨D,hD,hMoving⟩ := P.moving_bound hLC Cpot hCpot hW hWkin hN
  refine ⟨K,C,D,hK,hC,hD,?_⟩
  intro j e γ ρ he heκ hsmall hρ hρR a hγ hγ' g hg
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hρp : 0 < ρ := (zero_lt_one.trans hK).trans_le hρ
  have hKp : 0 < K := zero_lt_one.trans hK
  have hRK : 2*R ≤ ρ/K := (le_div_iff₀ hKp).2 (by nlinarith only [hρR])
  obtain ⟨S,hS,hsmallS,hCover⟩ := continuumMovingPlateauCoverage R P.S₀ P.w P.ε₁ K e ρ hRp
    (P.hL.le.trans P.hS₀) P.hw P.hε₁ hK he hsmall hρR
  obtain ⟨ha,ha'⟩ := continuumThresholdGridAngle_range P.η P.δ P.hη P.hδ j (Nat.le_of_lt_succ j.isLt)
  let θ₀ := continuumTurningAngle R P.η S P.w a
  let A₀ := S*Real.exp P.w
  have hRA₀ : R ≤ A₀ := (by linarith [P.hL] : R ≤ P.L).trans (P.hS₀.trans (hS.trans
    (le_mul_of_one_le_right (by linarith [P.hL,P.hS₀]) (Real.one_le_exp_iff.mpr P.hw.le))))
  obtain ⟨hθ,hτ,hUnit,hSol⟩ := hMoving j S e γ hS he heκ hsmallS hγ hγ'
  obtain ⟨hθ',hτ',hRange,hLeft,hCommon,hTail,hEst⟩ := P.turn a S ha ha' hS
  let g' : R3→ℂ := (ball (0:R3) R).indicator g
  have hg' : MemLp g' 2 volume := (Lp.memLp g).indicator (measurableSet_ball (x:=(0:R3)) (ε:=R)).nullMeasurableSet
  have hge : g'=ᵐ[volume] g := by
    filter_upwards [hg] with x hx
    unfold g'
    by_cases h : x∈ball (0:R3) R
    · simp [h]
    · simp [h,hx h]
  have hgLp : hg'.toLp g'=g := by
    apply Lp.ext
    exact hg'.coeFn_toLp.trans hge
  have hg'L (x : R3) (hx : x∉ball (0:R3) P.L) : g' x=0 := by
    unfold g'
    exact indicator_of_notMem (fun h=>hx (ball_subset_ball (by linarith [P.hL]) h)) _
  obtain ⟨y,hy,hKI,hMI,hX⟩ := hSol g' hg' hg'L
  rw [hgLp] at hX
  let E := (e:ℂ)*Complex.exp ((γ:ℂ)*Complex.I)
  let T₀ := mol.continuumContourOperator W θ₀ hθ E R 1 hRp (by norm_num) hQ hτ
  have hy' : ContinuumWeakEquation continuumPhysicalH1Jet T₀ (fun x=>continuumPhysicalSlope θ₀ ‖x‖) y g := by
    intro z
    rw [hy z]
    apply integral_congr_ae
    filter_upwards [hge] with x hx
    rw [hx]
  have hEq := continuumContour_solution_eq T₀ hUnit θ₀ hθ 1 (by norm_num) hτ g y hy'
  obtain ⟨α,hα,hPlateau⟩ := continuumTurningAngle_plateau R P.η S P.w a (ρ/K) (K*ρ) hRp hθ hCommon hTail hRK hCover
  have hαp : 0 ≤ α := by rcases hα with h|h <;> rw [h] <;> linarith [P.hη]
  have hαb : α ≤ Real.pi := by rcases hα with h|h <;> rw [h] <;> linarith [P.hη,P.hδ,P.hδ',Real.pi_pos]
  obtain ⟨s,l,u,t,hsK,htK,hs,hsl,hlρ,hρu,hut,ht⟩ := continuumLensInterval_exists K ρ hK hρp
  have hBθ (r : ℝ) : |θ₀ r| ≤ 4 := by
    obtain ⟨hh,hh'⟩ := hRange r
    rw [abs_of_nonneg hh]
    linarith [hh',ha',P.hδ',Real.pi_lt_four]
  let Ω := continuumAnnulus (ρ/K) (K*ρ)
  have hgΩ : ∀ᵐ x : R3,x ∈ Ω → g x=0 := by
    filter_upwards [hg] with x hx hxo
    apply hx
    have hnorm : R < ‖x‖ := (by linarith [hRK] : R ≤ ρ/K).trans_lt hxo.1
    simpa [mem_ball,dist_zero_right,not_lt] using hnorm.le
  have hQρ (i) : 2*(4*‖mol.position i‖+1) ≤ ρ/K :=
    (mul_le_mul_of_nonneg_left (hQ i) (by norm_num)).trans hRK
  have hαβ : |-α| ≤ Real.pi := by rw [abs_neg,abs_of_nonneg hαp];exact hαb
  obtain ⟨T,B,hT,hB,hθ₁,hτ₁,hB₁,hLeft₁,hTail₁,hReal,hUnit₁,hBound⟩ :=
    hLens hLC W Cpot hCpot hW hWkin θ₀ hθ R 1 4 A₀ a hRp (by norm_num) (by norm_num)
      hRA₀ hBθ hτ hLeft hTail hN e γ ρ α (-α) s l u t he
      (by linarith [P.hη]) (by linarith [P.hη]) hρ hαβ hQρ (by linarith [hRK]) hsK htK hs hsl
      (hlρ.trans hρu).le hut ht hPlateau g hgΩ hUnit
  let θ₁ := continuumLensProfile θ₀ (-α) s l u t
  have hReal' (r : ℝ) (hr : r∈Icc l u) : θ₁ r=0 := by exact (hReal r hr).trans (add_neg_cancel α)
  have hRange₁ (r : ℝ) : 0 ≤ θ₁ r ∧ θ₁ r ≤ a := by
    by_cases hr : r∈Ioc s t
    · have hθr : θ₀ r=α := (hPlateau r ⟨hsK.trans hr.1,hr.2.trans_lt htK⟩).1
      obtain ⟨h₁,h₂⟩ := continuumLensBump_range s l u t r
      have haα : α ≤ a := by rcases hα with h|h <;> rw [h] <;> linarith
      change 0 ≤ θ₀ r+(-α)*continuumLensBump s l u t r ∧ θ₀ r+(-α)*continuumLensBump s l u t r ≤ a
      rw [hθr]
      constructor <;> nlinarith [mul_nonneg hαp h₁,mul_le_of_le_one_right hαp h₂]
    · change 0 ≤ continuumLensProfile θ₀ (-α) s l u t r ∧ continuumLensProfile θ₀ (-α) s l u t r ≤ a
      rw [continuumLensProfile_outside θ₀ (-α) s l u t hsl hut r hr]
      exact hRange r
  refine ⟨θ₁,T,B,max A₀ t,l,u,hT,hB,hθ₁,hτ₁,hRA₀.trans (le_max_left _ _),hB₁,hRange₁,hLeft₁,hTail₁,
    (hRp.trans_le (by linarith [hRK])).trans (hsK.trans hsl),hlρ,hρu,hReal',hUnit₁,?_⟩
  have hMass := continuumMovingAnnulusMass_le y ρ e K hρp.le hKp.le he.le hKI hMI
  have hnormE : ‖E‖=e := by unfold E;rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hZ : 0 ≤ 1+Real.sqrt ρ+Real.sqrt e*ρ := by positivity
  have hLocal := hMass.trans (mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _))
  filter_upwards [hBound] with w hw
  have hsub : Ioc l u⊆Ioc s t := fun _ hr=>⟨hsl.trans hr.1,hr.2.trans hut.le⟩
  filter_upwards [hw.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with r hr
  rw [hnormE,hEq] at hr
  have hExp : Real.exp (C*|-α| *(1+Real.sqrt ρ+Real.sqrt e*ρ)) ≤ Real.exp (C*Real.pi*(1+Real.sqrt ρ+Real.sqrt e*ρ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαβ hC.le) hZ)
  exact hr.trans (by
    calc
      _ ≤ C*(1+Real.sqrt ρ+Real.sqrt e*ρ)^2*Real.exp (C*Real.pi*(1+Real.sqrt ρ+Real.sqrt e*ρ))*l2NormOn Ω (continuumPhysicalH1Jet none y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) (l2NormOn_nonneg _ _)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hLocal (show 0 ≤ C*(1+Real.sqrt ρ+Real.sqrt e*ρ)^2*
          Real.exp (C*Real.pi*(1+Real.sqrt ρ+Real.sqrt e*ρ)) by positivity)
        nlinarith only [h])

end MolecularGround
