module
public import MolecularGround.Analysis.ContinuumThresholdGridCoverage
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

structure Molecule.ContinuumThresholdSheetData (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (R : ℝ) (hR : 1≤R)
    (hQ : ∀ i,4*‖mol.position i‖+1≤R) where
  η : ℝ
  δ : ℝ
  L : ℝ
  Lμ : ℝ
  S₀ : ℝ
  w : ℝ
  μ : ℝ→ℝ
  C : ℝ
  ε₁ : ℝ
  κ : ℝ
  K : ℝ
  hη : 0<η
  hδ : 12*η<δ
  hδ' : δ<Real.pi/16
  hL : 2*R<L
  hLμ : L≤Lμ
  hS₀ : L≤S₀
  hw : 0<w
  hC : 0<C
  hε₁ : 0<ε₁
  hκ : 0<κ
  hκ1 : κ≤1
  hK : 0<K
  hμ : ContDiff ℝ ∞ μ
  hμflat : ∀ r<L,μ r=0
  hμp : ∀ r,0≤μ r
  hGrow : ∀ r≥0,Real.exp (μ r)≤1+r
  hTail : ∀ r≥0,r*Real.exp (-μ r)≤2*Lμ
  turn : ∀ a S : ℝ,4*η≤a → a≤Real.pi/2+δ → S₀≤S →
    let θ := continuumTurningAngle R η S w a
    let J := continuumPhysicalH1Jet
    ∃ hθ : ContDiff ℝ ∞ θ, ∃ hτ : ∀ r,|r*deriv θ r|≤1,
    (∀ r,0≤θ r ∧ θ r≤a) ∧ (∀ r≤R,θ r=0) ∧
    (∀ r≤S,θ r=continuumFixedThresholdAngle R η r) ∧ (∀ r≥S*Real.exp w,θ r=a) ∧
    let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 (zero_lt_one.trans_le hR) (by norm_num) hQ hτ
    ∀ (ν : ℝ→ℝ), (ν=(fun _=>0) ∨ ν=μ) → ∀ (ρ α : ℝ),0≤ρ → ρ≤1 →
      ρ*(S*Real.exp w)≤ε₁ → 4*η≤2*a+α → 2*a+α≤Real.pi-4*η →
      ∀ (v : ContinuumPhysicalH1) (s : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight ν s) 2 volume),
      ContinuumWeakEquation J (T ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I))) (fun x=>continuumPhysicalSlope θ ‖x‖) v s →
      Integrable (continuumWeightedKineticDensity J ν v) ∧ Integrable (continuumWeightedMassDensity J ν ρ v) ∧
      continuumWeightedXNorm J ν ρ v≤C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖)
  grid : ∀ j : Fin 4,
    let a := continuumThresholdGridAngle η δ j
    let θ := continuumTurningAngle R η S₀ w a
    ∃ hθ : ContDiff ℝ ∞ θ,∃ hτ : ∀ r,|r*deriv θ r|≤1,
    mol.ContinuumThresholdBound W R (zero_lt_one.trans_le hR) hQ θ hθ hτ a (4*η) κ K

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumThresholdSheetData_common (mol : Molecule) (hLC : LocalCompactness)
    (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R : ℝ) (hR : 1≤R) (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (M : ℝ) (hM : 0≤M) (hMd : ∀ r,|deriv Real.smoothTransition r|≤M) :
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let η := min (Real.pi/1000) (1/(16*(M+1)))
    let δ := 24*η
    ∃ P : mol.ContinuumThresholdSheetData W R hR hQ, P.η=η ∧ P.δ=δ := by
  intro hQ η δ
  obtain ⟨Lb,μb,Cb,κb,Kb,hη,hδ,hδ',hLb,hCb,hκb,hκb1,hKb,hμb,hμbp,hGrowb,hTailb,
    hθb,hτb,hθBb,hFlatb,hPlateaub,hEstb,hFirst⟩ :=
    mol.continuumFirstContour_threshold_common hLC hn W Cpot hCpot hW hWkin R hR hN M hM hMd
  let θb := continuumFixedThresholdAngle R η
  let J := continuumPhysicalH1Jet
  let T := fun E=>mol.continuumContourOperator W θb hθb E R 1 (zero_lt_one.trans_le hR) (by norm_num) hQ hτb
  have hBase : mol.ContinuumThresholdBound W R (zero_lt_one.trans_le hR) hQ θb hθb hτb (4*η) (4*η) κb Kb := by
    intro ρ α hρ hρκ hα hα' E
    have hα1 : 4*η≤8*η+α := by linarith
    have hα2 : 8*η+α≤Real.pi-4*η := by linarith
    obtain ⟨hU,hB⟩ := hFirst ρ α hρ hρκ hα1 hα2
    refine ⟨hU,?_⟩
    intro v g hS hv
    have hbb := hEstb (fun _=>0) (Or.inl rfl) ρ α hρ.le (hρκ.trans hκb1) hα1 hα2 v g hS hv
    let hR' : MemLp (continuumRadiusMass g) 2 volume := continuumWeightedSourceRight_zero g ▸ hS
    have hNorm : ‖hR'.toLp _‖=‖hS.toLp _‖ := by rw [Lp.norm_toLp,Lp.norm_toLp,continuumWeightedSourceRight_zero]
    have h := hB v g hR' hv
    rw [hNorm] at h
    exact ⟨hbb.1,hbb.2.1,h⟩
  obtain ⟨L,Lμ,S₀,w,μ,C,ε₁,hL,hLμ,hS₀,hw,hC,hε₁,hμ,hμflat,hμp,hGrow,hTail,hTurn⟩ :=
    mol.continuumTurningEstimate hn W Cpot hCpot hW hWkin R η δ hR hN hη hδ hδ' hτb
  have hGrid := mol.continuumThresholdGrid_induction hLC W Cpot hCpot hW hWkin R L Lμ S₀ w η δ C ε₁
    hR hL hLμ hS₀ hw hη hδ hδ' hC hε₁ hN μ hμ hμp hμflat hTail
    ⟨hθb,hτb,κb,Kb,hκb,hKb,hBase⟩ (fun a ha ha'=>hTurn a S₀ ha ha' le_rfl)
  obtain ⟨κ,K,hκ,hK,hBound⟩ := mol.continuumThresholdGrid_uniform W R η δ S₀ w (zero_lt_one.trans_le hR) hQ
    (fun j=>hGrid j (Nat.le_of_lt_succ j.isLt))
  exact ⟨⟨η,δ,L,Lμ,S₀,w,μ,C,ε₁,min κ 1,K,hη,hδ,hδ',hL,hLμ,hS₀,hw,hC,hε₁,lt_min hκ zero_lt_one,min_le_right _ _, hK,
    hμ,hμflat,hμp,hGrow,hTail,hTurn,fun j=>by obtain ⟨hθ,hτ,h⟩ := hBound j;exact ⟨hθ,hτ,h.mono (min_le_left _ _) le_rfl⟩⟩,rfl,rfl⟩

end MolecularGround
