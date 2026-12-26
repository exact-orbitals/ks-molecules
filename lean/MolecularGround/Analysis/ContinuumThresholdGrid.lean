module
public import MolecularGround.Analysis.ContinuumThresholdNextEstimate
public import MolecularGround.Analysis.ContinuumTurningEstimate
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

/-- Four plateau angles suffice: adjacent closed sectors overlap, and the
first and last angles reach both edges of the desired energy sheet. -/
def continuumThresholdGridAngle (η δ : ℝ) (n : ℕ) : ℝ :=
  4*η+((Real.pi/2+δ-4*η)/3)*(n:ℝ)

theorem continuumThresholdGridAngle_range (η δ : ℝ) (hη : 0<η) (hδ : 12*η<δ) (n : ℕ) (hn : n≤3) :
    4*η≤continuumThresholdGridAngle η δ n ∧ continuumThresholdGridAngle η δ n≤Real.pi/2+δ := by
  unfold continuumThresholdGridAngle
  have h : 0≤(Real.pi/2+δ-4*η)/3 := by linarith [Real.pi_pos]
  have hn' : (n:ℝ)≤3 := by exact_mod_cast hn
  have h1 := mul_nonneg h (Nat.cast_nonneg n)
  have h2 := mul_le_mul_of_nonneg_left hn' h
  constructor <;> linarith

theorem continuumThresholdGridAngle_overlap (η δ : ℝ) (hη : 0<η) (hδ : 12*η<δ) (hδ' : δ<Real.pi/16) (n : ℕ) :
    let a := continuumThresholdGridAngle η δ n
    let b := continuumThresholdGridAngle η δ (n+1)
    let α := Real.pi/2-(a+b)
    4*η≤2*a+α ∧ 2*a+α≤Real.pi-4*η ∧
    4*η≤2*b+α ∧ 2*b+α≤Real.pi-4*η := by
  intro a b α
  have hStep : b-a=(Real.pi/2+δ-4*η)/3 := by unfold b a continuumThresholdGridAngle;push_cast;ring
  have hpos : 0≤b-a := by rw [hStep];linarith [Real.pi_pos]
  have hBound : b-a≤Real.pi/2-4*η := by rw [hStep];linarith [Real.pi_pos]
  unfold α
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem continuumThresholdGridAngle_zero (η δ : ℝ) : continuumThresholdGridAngle η δ 0=4*η := by simp [continuumThresholdGridAngle]
theorem continuumThresholdGridAngle_last (η δ : ℝ) : continuumThresholdGridAngle η δ 3=Real.pi/2+δ := by
  unfold continuumThresholdGridAngle
  push_cast
  ring

/-- The exact inverse estimate, with the integrability part of the
underlying exterior estimate retained for subsequent direct comparisons. -/
def Molecule.ContinuumThresholdBound (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (R : ℝ) (hR : 0<R) (hQ : ∀ i,4*‖mol.position i‖+1≤R)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (hτ : ∀ r,|r*deriv θ r|≤1)
    (a θmin κ K : ℝ) : Prop :=
  let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 hR (by norm_num) hQ hτ
  let J := continuumPhysicalH1Jet
  ∀ ρ α : ℝ,0<ρ → ρ≤κ → θmin≤2*a+α → 2*a+α≤Real.pi-θmin →
    let E := (ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I)
    IsUnit (T E) ∧
    ∀ (v : ContinuumPhysicalH1) (g : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight (fun _=>0) g) 2 volume),
      ContinuumWeakEquation J (T E) (fun x=>continuumPhysicalSlope θ ‖x‖) v g →
      Integrable (continuumWeightedKineticDensity J (fun _=>0) v) ∧
      Integrable (continuumWeightedMassDensity J (fun _=>0) ρ v) ∧
      continuumWeightedXNorm J (fun _=>0) ρ v≤K*‖hS.toLp _‖

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumThresholdGrid_induction (mol : Molecule) (hLC : LocalCompactness)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (R L Lμ S w η δ C ε₁ : ℝ) (hR : 1≤R) (hL : 2*R<L) (hLμ : L≤Lμ) (hS : L≤S)
    (hw : 0<w) (hη : 0<η) (hδ : 12*η<δ) (hδ' : δ<Real.pi/16)
    (hC : 0<C) (hε₁ : 0<ε₁)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (μ : ℝ→ℝ) (hμ : ContDiff ℝ ∞ μ) (hμp : ∀ r,0≤μ r)
    (hμflat : ∀ r<L,μ r=0) (hμB : ∀ r≥0,r*Real.exp (-μ r)≤2*Lμ) :
    let hR0 := zero_lt_one.trans_le hR
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let θb := continuumFixedThresholdAngle R η
    (∃ hθ : ContDiff ℝ ∞ θb,∃ hτ : ∀ r,|r*deriv θb r|≤1,
      ∃ κ K,0<κ ∧ 0<K ∧ mol.ContinuumThresholdBound W R hR0 hQ θb hθ hτ (4*η) (4*η) κ K) →
    (∀ a : ℝ,4*η≤a → a≤Real.pi/2+δ →
      let θ := continuumTurningAngle R η S w a
      let J := continuumPhysicalH1Jet
      ∃ hθ : ContDiff ℝ ∞ θ, ∃ hτ : ∀ r,|r*deriv θ r|≤1,
      (∀ r,0≤θ r ∧ θ r≤a) ∧ (∀ r≤R,θ r=0) ∧
      (∀ r≤S,θ r=θb r) ∧ (∀ r≥S*Real.exp w,θ r=a) ∧
      let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 hR0 (by norm_num) hQ hτ
      ∀ (ν : ℝ→ℝ), (ν=(fun _=>0) ∨ ν=μ) → ∀ (ρ α : ℝ),0≤ρ → ρ≤1 →
        ρ*(S*Real.exp w)≤ε₁ → 4*η≤2*a+α → 2*a+α≤Real.pi-4*η →
        ∀ (v : ContinuumPhysicalH1) (s : R3→ℂ) (hS : MemLp (continuumWeightedSourceRight ν s) 2 volume),
        ContinuumWeakEquation J (T ((ρ:ℂ)*Complex.exp ((α:ℂ)*Complex.I))) (fun x=>continuumPhysicalSlope θ ‖x‖) v s →
        Integrable (continuumWeightedKineticDensity J ν v) ∧
        Integrable (continuumWeightedMassDensity J ν ρ v) ∧
        continuumWeightedXNorm J ν ρ v≤C*(‖hS.toLp _‖+‖continuumBallMultiplier L (J none v)‖)) →
    ∀ n : ℕ,n≤3 →
      let a := continuumThresholdGridAngle η δ n
      let θ := continuumTurningAngle R η S w a
      ∃ hθ : ContDiff ℝ ∞ θ,∃ hτ : ∀ r,|r*deriv θ r|≤1,
      ∃ κ K,0<κ ∧ 0<K ∧ mol.ContinuumThresholdBound W R hR0 hQ θ hθ hτ a (4*η) κ K := by
  intro hR0 hQ θb hBase hTurn n hn
  have hS0 : 0<S := (by linarith : 0<L).trans_le hS
  let A := S*Real.exp w
  have hA : 0<A := mul_pos hS0 (Real.exp_pos _)
  have hRA : R≤A := (by linarith : R≤L).trans (hS.trans (le_mul_of_one_le_right hS0.le (Real.one_le_exp_iff.mpr hw.le)))
  let κnew := min 1 (ε₁/A)
  have hκnew : 0<κnew := lt_min zero_lt_one (by positivity)
  have hκ1 : κnew≤1 := min_le_left _ _
  have hκA : κnew*A≤ε₁ := (le_div_iff₀ hA).1 (min_le_right _ _)
  induction n with
  | zero =>
      obtain ⟨hθ,hτ,κ,K,hκ,hK,hB⟩ := hBase
      have he : continuumTurningAngle R η S w (continuumThresholdGridAngle η δ 0)=θb := by
        funext r
        rw [continuumThresholdGridAngle_zero]
        unfold continuumTurningAngle
        simp [θb]
      change ∃ hθ0 : ContDiff ℝ ∞ (continuumTurningAngle R η S w (continuumThresholdGridAngle η δ 0)),
        ∃ hτ0 : ∀ r,|r*deriv (continuumTurningAngle R η S w (continuumThresholdGridAngle η δ 0)) r|≤1,
        ∃ κ0 K0,0<κ0 ∧ 0<K0 ∧ mol.ContinuumThresholdBound W R hR0 hQ
          (continuumTurningAngle R η S w (continuumThresholdGridAngle η δ 0)) hθ0 hτ0 (continuumThresholdGridAngle η δ 0) (4*η) κ0 K0
      rw [he,continuumThresholdGridAngle_zero]
      exact ⟨hθ,hτ,κ,K,hκ,hK,hB⟩
  | succ n ih =>
      let a := continuumThresholdGridAngle η δ n
      let b := continuumThresholdGridAngle η δ (n+1)
      let θ₀ := continuumTurningAngle R η S w a
      let θ₁ := continuumTurningAngle R η S w b
      obtain ⟨hθ₀,hτ₀,κprev,Cprev,hκprev,hCprev,hPrev⟩ := ih (by omega)
      obtain ⟨ha,ha'⟩ := continuumThresholdGridAngle_range η δ hη hδ n (by omega)
      obtain ⟨hb,hb'⟩ := continuumThresholdGridAngle_range η δ hη hδ (n+1) hn
      obtain ⟨hθ₀',hτ₀',hRng₀,hFlat₀,hCommon₀,hTail₀,hEst₀⟩ := hTurn a ha ha'
      obtain ⟨hθ₁,hτ₁,hRng₁,hFlat₁,hCommon₁,hTail₁,hEst₁⟩ := hTurn b hb hb'
      let α := Real.pi/2-(a+b)
      have hOverlap : 4*η≤2*a+α ∧ 2*a+α≤Real.pi-4*η ∧ 4*η≤2*b+α ∧ 2*b+α≤Real.pi-4*η :=
        continuumThresholdGridAngle_overlap η δ hη hδ hδ' n
      have hB₀ (r : ℝ) : |θ₀ r|≤4 := by
        have h : 0≤θ₀ r ∧ θ₀ r≤a := hRng₀ r
        rw [abs_of_nonneg h.1]
        linarith [h.2,ha',Real.pi_lt_four]
      have hB₁ (r : ℝ) : |θ₁ r|≤4 := by
        have h : 0≤θ₁ r ∧ θ₁ r≤b := hRng₁ r
        rw [abs_of_nonneg h.1]
        linarith [h.2,hb',Real.pi_lt_four]
      have hAngle (r : ℝ) (_ : r≥R) : |θ₀ r-θ₁ r|<2*Real.pi := by
        have h0 : 0≤θ₀ r ∧ θ₀ r≤a := hRng₀ r
        have h1 : 0≤θ₁ r ∧ θ₁ r≤b := hRng₁ r
        exact abs_lt.2 ⟨by linarith [h0.1,h1.2,hb',Real.pi_pos],by linarith [h0.2,h1.1,ha',Real.pi_pos]⟩
      have hCommon (r : ℝ) (hr : r<L) : θ₀ r=θ₁ r :=
        (hCommon₀ r (hr.le.trans hS)).trans (hCommon₁ r (hr.le.trans hS)).symm
      have hNext := mol.continuumThresholdNextEstimate hLC W Cpot hCpot hW hWkin θ₀ θ₁ hθ₀ hθ₁
        R A A (1/16) 4 a b (Real.pi/2) α (4*η) L hR0 hRA hRA (by norm_num) (by norm_num)
        (by norm_num) (by linarith) (by positivity) hN hFlat₀ hFlat₁ hTail₀ hTail₁ hB₀ hB₁ hτ₀ hτ₁
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hOverlap.1 hOverlap.2.1 hOverlap.2.2.1 hOverlap.2.2.2
        hAngle hCommon μ hμ hμp hμflat Cprev C (2*Lμ) κprev κnew hCprev.le hC (by linarith) hκprev hκnew hμB hPrev
      obtain ⟨κ,K,hκ,hK,hBound⟩ := hNext (by
        intro ν hν ρ β hρ hρκ hβ hβ' v g hG hv
        exact hEst₁ ν hν ρ β hρ.le (hρκ.trans hκ1)
          ((mul_le_mul_of_nonneg_right hρκ hA.le).trans hκA) hβ hβ' v g hG hv)
      exact ⟨hθ₁,hτ₁,κ,K,hκ,hK,hBound⟩

end MolecularGround
