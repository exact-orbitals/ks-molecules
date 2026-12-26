module
public import MolecularGround.Analysis.ContinuumCutoffDualTest
open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem Molecule.continuumCutoffLocalComparison (mol : Molecule)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (θ τ θ' τ' : ℝ→ℝ) (hθ : Measurable θ) (hτm : Measurable τ)
    (hθ' : Measurable θ') (hτm' : Measurable τ') (E : ℂ)
    (R T T' S : ℝ) (hR : 0<R) (hT : 0≤T) (hT' : 0≤T')
    (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (hτ' : ∀ r,|τ' r|≤T')
    (hcommon : ∀ r<S,θ r=θ' r ∧ τ r=τ' r)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hB : IsBoundedSmooth (fun x : R3=>φ ‖x‖))
    (hb : ∀ r<R,deriv φ r=0) (hcut : ∀ r≥S,φ r=0 ∧ deriv φ r=0)
    (L a r s t b D K e : ℝ) (hL : 0<L) (ha : 0≤a) (hr : 0≤r) (hs : 2*L≤ s)
    (hst : s ≤ t) (h4 : 4*r≤ s) (hb0 : 0≤b) (hD : 0≤D) (hK : 0≤K) (he : 0≤e)
    (hφ1 : ∀ x<r,φ x=1) (hsupp : ∀ x,deriv φ x≠0 → s ≤ x ∧ x ≤ t)
    (hφB : ∀ x,s ≤ x → x ≤ t → |deriv φ x| ≤ b)
    (hνB : ∀ x,s ≤ x → x ≤ t → |deriv (continuumStretchedLogWeight L a) x| ≤ D)
    (v v' : ContinuumPhysicalH1) (g : R3→ℂ) :
    let J := continuumPhysicalH1Jet
    let A := continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ)
    let B := continuumTotalContourForm J W E
      (mol.continuumPhysicalContourCoefficients θ' τ' hθ' hτm' E R T' hR hT' hQ hτ')
    let q := fun x : R3=>continuumContourQP (θ ‖x‖) (τ ‖x‖)
    let ν := continuumStretchedLogWeight L a
    let z := v-v'
    ContinuumWeakEquation J A q v g →
    ContinuumWeakEquation J B (fun x=>continuumContourQP (θ' ‖x‖) (τ' ‖x‖)) v' g →
    Integrable (continuumWeightedKineticDensity J (fun _=>0) z) →
    Integrable (continuumWeightedMassDensity J (fun _=>0) e z) →
    (∀ (f : ContinuumL2) (hf : MemLp (continuumWeightedSourceRight ν f) 2 volume),
      ∃ y : ContinuumPhysicalH1,ContinuumWeakEquation J A q y f ∧
        Integrable (continuumWeightedKineticDensity J ν y) ∧
        Integrable (continuumWeightedMassDensity J ν e y) ∧
        continuumWeightedXNorm J ν e y≤K*‖hf.toLp _‖) →
    l2NormOn (ball 0 r) (J none z)≤
      (b/2*(2*Real.sqrt t+D*t)*K*Real.sqrt r)*Real.exp (-a*Real.sqrt s/2)*
        continuumWeightedXNorm J (fun _=>0) e z := by
  intro J A B q ν z hv hv' hKz hMz hInv
  let u := J none z
  let f := continuumThresholdLocalTest u θ τ r
  have hu : MemLp u 2 (volume.restrict (ball 0 r)) := (Lp.memLp u).restrict _
  have hf : MemLp f 2 volume := continuumThresholdLocalTest_memLp u θ τ hθ hτm r hu
  let F := hf.toLp f
  obtain ⟨hfW,hfWB⟩ := continuumCutoffDualTest_weighted u θ τ hθ hτm L a r hL ha hr hu
  have hAE : continuumWeightedSourceRight ν F =ᵐ[volume] continuumWeightedSourceRight ν f := by
    filter_upwards [hf.coeFn_toLp] with x hx
    unfold continuumWeightedSourceRight
    rw [hx]
  have hFW := (memLp_congr_ae hAE).2 hfW
  obtain ⟨y,hy,hKy,hMy,hyB⟩ := hInv F hFW
  have hy' : ContinuumWeakEquation J A q y f := by
    intro w
    rw [hy w]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hFWB : ‖hFW.toLp _‖≤Real.sqrt r*Real.exp (a*Real.sqrt r)*l2NormOn (ball 0 r) u := by
    rw [Lp.norm_toLp,eLpNorm_congr_ae hAE]
    rw [Lp.norm_toLp] at hfWB
    exact hfWB
  have hsf : ∀ᵐ x, (φ ‖x‖:ℂ)*f x=f x := by
    filter_upwards [] with x
    by_cases hx : x∈ball (0:R3) r
    · have hx' : ‖x‖<r := by simpa [mem_ball,dist_zero_right] using hx
      simp [hφ1 _ hx']
    · simp [f,continuumThresholdLocalTest,hx]
  obtain ⟨hI,hEq⟩ := mol.continuumCutoffSource_identity W hW θ τ θ' τ' hθ hτm hθ' hτm' E R T T' S hR hT hT' hQ hτ hτ' hcommon
    φ hφ hB hb hcut v v' y g f hsf hv hv' hy'
  have hstpos : 0<s := (by positivity : 0<2*L).trans_le hs
  have ht : 0≤t := hstpos.le.trans hst
  have hνlower : ∀ x,s ≤ x → x ≤ t → a*Real.sqrt s ≤ ν x := by
    intro x hx _
    change a*Real.sqrt s≤continuumStretchedLogWeight L a x
    rw [continuumStretchedLogWeight_tail hL (hs.trans hx)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) ha
  have hEst := continuumCutoffWeighted_estimate ν φ θ τ e s t b D (a*Real.sqrt s) he ht hb0 hD hsupp hνlower hφB hνB y z hKy hMy hKz hMz
  have hEqN := congrArg norm hEq
  have hEst' : ‖continuumBilinearIntegral (J none z) q f‖ ≤ b/2*Real.exp (-(a*Real.sqrt s))*(2*Real.sqrt t+D*t)*(continuumWeightedXNorm J ν e y*continuumWeightedXNorm J (fun _=>0) e z) := hEqN.trans_le hEst
  clear hEst
  have hMass := continuumThresholdLocalTest_massSq u θ τ r hu
  change ‖continuumBilinearIntegral u q f‖=_ at hMass
  change ‖continuumBilinearIntegral u q f‖≤_ at hEst'
  rw [hMass,←l2NormOn_sq hu,Real.sqrt_sq (l2NormOn_nonneg _ _)] at hEst'
  let X := continuumWeightedXNorm J (fun _=>0) e z
  let N := l2NormOn (ball 0 r) u
  have hN : 0≤N := l2NormOn_nonneg _ _
  have hX : 0≤X := Real.sqrt_nonneg _
  have hY : continuumWeightedXNorm J ν e y≤K*(Real.sqrt r*Real.exp (a*Real.sqrt r)*N) :=
    hyB.trans (mul_le_mul_of_nonneg_left hFWB hK)
  have hsqrt : Real.sqrt r≤Real.sqrt s/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hr,div_pow,Real.sq_sqrt hstpos.le]
    norm_num
    linarith
  have hExp : Real.exp (-(a*Real.sqrt s))*Real.exp (a*Real.sqrt r)≤Real.exp (-a*Real.sqrt s/2) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hsqrt ha]
  let C := (b/2*(2*Real.sqrt t+D*t)*K*Real.sqrt r)*Real.exp (-a*Real.sqrt s/2)
  have hC : 0≤C := by unfold C;positivity
  have hSq : N^2≤C*X*N := by
    calc
      _ ≤ b/2*Real.exp (-(a*Real.sqrt s))*(2*Real.sqrt t+D*t)*(continuumWeightedXNorm J ν e y*X) := hEst'
      _ ≤ b/2*Real.exp (-(a*Real.sqrt s))*(2*Real.sqrt t+D*t)*(K*(Real.sqrt r*Real.exp (a*Real.sqrt r)*N)*X) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY hX) (by positivity)
      _ = (b/2*(2*Real.sqrt t+D*t)*K*Real.sqrt r*X*N)*(Real.exp (-(a*Real.sqrt s))*Real.exp (a*Real.sqrt r)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq (by unfold C;ring)
  change N≤C*X
  by_cases h0 : N=0
  · rw [h0];positivity
  · exact le_of_mul_le_mul_right (by nlinarith only [hSq]) (lt_of_le_of_ne hN (fun h=>h0 h.symm))

end MolecularGround
