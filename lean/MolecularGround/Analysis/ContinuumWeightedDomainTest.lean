module

public import MolecularGround.Analysis.ContinuumRadialWeightConjugate
public import MolecularGround.Analysis.ContinuumExactWeakForm

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The precise phase-weighted left test jet belongs to the weak
form domain. Bounded weights are used here before the limiting argument. -/
theorem continuumWeightedDomainTest_exists
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (hV : ∀ (f : R3→ℂ) (g : Fin 3→R3→ℂ), HasH1Gradient f g → ∃ u : H, J none u =ᵐ[volume] f)
    (μ φ : ℝ→ℝ) (hm : ContDiff ℝ ∞ μ) (hp : ContDiff ℝ ∞ φ)
    (R B M P : ℝ) (hR : 0<R) (hM : 0≤M) (hP : 0≤P)
    (hflatμ : ∀ t<R, μ t=μ 0) (hflatφ : ∀ t<R, φ t=φ 0)
    (hB : ∀ t, μ t≤B) (hμ : ∀ t, |deriv μ t|≤M) (hφ : ∀ t, |deriv φ t|≤P)
    (v : H) :
    ∃ u : H, ∀ᵐ x ∂volume, (fun i => star (J i u x))=
      continuumWeightedTestJet (Real.exp (μ ‖x‖)) (φ ‖x‖) 0 (deriv μ ‖x‖) (deriv φ ‖x‖) 0
        (continuumDirection x) (fun i => J i v x) := by
  let a : R3→ℝ := fun x => continuumRadialWeightCos μ φ ‖x‖
  let b : R3→ℝ := fun x => continuumRadialWeightSin μ φ ‖x‖
  obtain ⟨ha,hb⟩ := continuumRadialWeight_boundedSmooth μ φ hm hp R B M P hR hM hP hflatμ hflatφ hB hμ hφ
  let f : R3→ℂ := fun x => ((a x:ℂ)+Complex.I*(b x:ℂ))*J none v x
  let g : Fin 3→R3→ℂ := fun i x => ((a x:ℂ)+Complex.I*(b x:ℂ))*J (some i) v x+
    (((partialDeriv i a x:ℝ):ℂ)+Complex.I*((partialDeriv i b x:ℝ):ℂ))*J none v x
  have hfg : HasH1Gradient f g := (hG v).mul_complex_parts ha hb
  obtain ⟨u,hu⟩ := hV f g hfg
  have hg (i : Fin 3) : J (some i) u =ᵐ[volume] g i :=
    (hG u).gradient_ae_eq hfg hu i
  refine ⟨u,?_⟩
  filter_upwards [hu,ae_all_iff.2 hg,isRelative_id.ae_ne (0:R3)] with x hx hgx hx0
  have hxne : x≠0 := by simpa using hx0
  have hval := continuumRadialWeight_scalar μ φ ‖x‖
  have hder := continuumRadialWeight_derivative_scalar μ φ (hm.differentiable (by simp)) (hp.differentiable (by simp)) ‖x‖
  funext i
  cases i with
  | none =>
    rw [hx]
    unfold f continuumWeightedTestJet a b
    rw [star_mul,hval]
    simp
    ring
  | some j =>
    rw [hgx j]
    unfold g continuumWeightedTestJet a b
    have hcpos : ContDiff ℝ ∞ (continuumRadialWeightCos μ φ) := by
      unfold continuumRadialWeightCos
      exact (Real.contDiff_exp.comp (contDiff_const.mul hm)).mul (Real.contDiff_cos.comp hp)
    have hspos : ContDiff ℝ ∞ (continuumRadialWeightSin μ φ) := by
      unfold continuumRadialWeightSin
      exact ((Real.contDiff_exp.comp (contDiff_const.mul hm)).mul (Real.contDiff_sin.comp hp)).neg
    rw [continuumRadialProfile_partialDeriv _ (hcpos.differentiable (by simp)) _ _ hxne,
      continuumRadialProfile_partialDeriv _ (hspos.differentiable (by simp)) _ _ hxne,
      continuumNorm_partialDeriv x hxne]
    have hdir : ‖x‖⁻¹*x j = continuumDirection x j := rfl
    rw [hdir]
    have hfact : (((deriv (continuumRadialWeightCos μ φ) ‖x‖ * continuumDirection x j:ℝ):ℂ)+
      Complex.I*((deriv (continuumRadialWeightSin μ φ) ‖x‖ * continuumDirection x j:ℝ):ℂ)) =
      (((deriv (continuumRadialWeightCos μ φ) ‖x‖:ℝ):ℂ)+Complex.I*((deriv (continuumRadialWeightSin μ φ) ‖x‖:ℝ):ℂ))*(continuumDirection x j:ℂ) := by
      push_cast
      ring
    rw [hfact,star_add,star_mul,star_mul,star_mul,hval,hder]
    simp only [Complex.star_def,Complex.conj_ofReal,sub_zero]
    push_cast
    ring

end MolecularGround
