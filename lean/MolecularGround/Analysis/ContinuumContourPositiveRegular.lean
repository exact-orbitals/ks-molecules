module
public import MolecularGround.Analysis.ContinuumContourPositiveAxis
public import MolecularGround.Analysis.ContinuumContourEnergyFamily
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Molecule.continuumContour_positive_regular (mol : Molecule) (hLC : LocalCompactness)
    (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1→L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0≤Cpot)
    (hW : ∀ v,W v=ᵐ[volume] fun x=>mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v,‖W v‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) v‖^2)
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R A d B θend α₀ b : ℝ) (hR : 0<R) (hRA : R≤A) (hd : 0<d) (hB : 1≤B) (hdB : d*B≤1/4)
    (hb : 0<b) (hθend : 0<θend) (hθend' : 2*θend<Real.pi)
    (hN : ∀ a,Real.exp (1/4)*(4*‖mol.position a‖+1)≤R)
    (hleft : ∀ r≤R,θ r=0) (hright : ∀ r≥A,θ r=θend)
    (hθB : ∀ r,|θ r|≤B) (hτ : ∀ r,|r*deriv θ r|≤1)
    (hα₀ : 0<α₀) (hα₀' : α₀<Real.pi) :
    let hQ : ∀ a,4*‖mol.position a‖+1≤R := fun a=>le_trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))) (hN a)
    let T := fun E=>mol.continuumContourOperator W θ hθ E R 1 hR (by norm_num) hQ hτ
    IsUnit (T (b:ℂ)) ∧ AnalyticAt ℂ (fun E=>Ring.inverse (T E)) (b:ℂ) := by
  intro hQ T
  have hTa : AnalyticAt ℂ T (b:ℂ) :=
    continuumPhysicalTotalForm_analyticAt continuumPhysicalH1Jet W mol θ (fun r=>r*deriv θ r)
      hθ.continuous.measurable (measurable_id.mul ((hθ.continuous_deriv (by simp)).measurable)) R 1 hR
      (by norm_num) hQ hτ (b:ℂ)
  obtain ⟨Q,C,hQunit,hC,hS⟩ := mol.continuumFredholmPhysical_decomposition hLC W Cpot hCpot hW hWkin θ hθ
    R A θend 0 b 1 zero_le_one hR hRA hb hQ hleft hright hτ (by linarith) (by linarith)
  have hS' : IsUnit (Q*T (b:ℂ)+C) := by simpa [T,Molecule.continuumContourOperator] using hS
  have hUpper := mol.continuumContour_positive_upper hLC W Cpot hCpot hW hWkin θ hθ
    R A d B θend α₀ b hR hRA hd hB hdB hb hθend hθend' hN hleft hright hθB hτ hα₀ hα₀'
  have hAlt := continuum_local_preconditioned_fredholm T (b:ℂ) hTa Q C hQunit hC hS'
  rcases hAlt with hBad|⟨hUnit,hM⟩
  · exfalso
    have hBad' := (continuumVerticalEnergy_tendsto (b:ℂ)).eventually (hBad.filter_mono nhdsWithin_le_nhds)
    obtain ⟨t,hn,hu⟩ := (hBad'.and hUpper).exists
    exact hn hu.1
  · let s := fun j : ContinuumTestIndex R=>
      (continuumTestSource θ hθ B 1 R hR (by linarith) (by norm_num) hθB hτ hleft j).distorted (1:ℂ)
    have hDense : ∀ u : ContinuumL2,(∀ j,continuumMatrixBilinear (s j) u=0)→u=0 := by
      intro u hu
      exact continuumAnalyticSource_density θ hθ B 1 R hR (by linarith) (by norm_num) hθB hτ hleft 1 u (by simpa using hu)
    have hu := continuumMatrixPole_remove_vertical s T (b:ℂ) hTa.continuousAt hM hUnit hDense (by
      intro i j n hn'
      have hp := continuumPhysicalMatrix_positive_scaled mol hn W hW b hb.le
        (continuumTestPhysical R hR i) (continuumTestPhysical R hR j) n hn'
      apply hp.congr'
      filter_upwards [hUpper] with t ht
      have he := ht.2 i j
      change (((t:ℂ)*Complex.I)^n)*continuumMatrixResolvent
        (continuumRealCoulombForm continuumPhysicalH1Jet W (continuumVerticalEnergy (b:ℂ) t)) _ _ =
        (((t:ℂ)*Complex.I)^n)*continuumMatrixResolvent (T (continuumVerticalEnergy (b:ℂ) t)) (s i) (s j)
      rw [he])
    refine ⟨hu,?_⟩
    have h := analyticAt_inverse (𝕜:=ℂ) hu.unit
    rw [hu.unit_spec] at h
    exact h.comp hTa

end MolecularGround
