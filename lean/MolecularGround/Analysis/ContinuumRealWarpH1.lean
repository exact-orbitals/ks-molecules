module
public import MolecularGround.Analysis.ContinuumRealWarpGradient
public import MolecularGround.Analysis.Limits
open MeasureTheory Set Filter
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumRealWarpGradient_limit {K : Set R3} {u : ℕ→R3→ℂ} {f : R3→ℂ}
    {v : ℕ→Fin 3→R3→ℂ} {g : Fin 3→R3→ℂ}
    (hu : L2Limit K u f) (hum : ∀ k,Measurable (u k)) (hfm : Measurable f)
    (hv : ∀ i,L2Limit K (fun k=>v k i) (g i)) (hvm : ∀ k i,Measurable (v k i))
    (hgm : ∀ i,Measurable (g i))
    (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (i : Fin 3) :
    L2Limit univ (fun k=>continuumRealWarpGradient θ σ (u k) (v k) i)
      (continuumRealWarpGradient θ σ f g i) := by
  have hU := continuumRealWarpCompose_limit hu hum hfm θ hθ σ T M R hR hT hM hsmall hB hτ hflat
  have hV (j : Fin 3) := continuumRealWarpCompose_limit (hv j) (fun k=>hvm k j) (hgm j) θ hθ σ T M R hR hT hM hsmall hB hτ hflat
  have h0 := (hV i).smul (a:=fun x=>continuumRealWarpScale θ σ x^2)
    ((continuumRealWarpScale_measurable θ hθ.continuous.measurable σ).pow_const 2).aestronglyMeasurable
    (C:=Real.exp (|σ| * M)^2) (fun x _=>by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (continuumRealWarpScale_pos θ σ x).le (continuumRealWarpScale_bounds θ σ M hB x).2 2)
  have h1 := hU.smul (continuumRealWarpGradValueCoeff_measurable θ hθ σ i).aestronglyMeasurable
    (fun x _=>continuumRealWarpGradValueCoeff_bound θ hθ σ R T M hR hT hB hτ hflat i x)
  have h2 (j : Fin 3) := (hV j).smul (continuumRealWarpGradCrossCoeff_measurable θ hθ σ i j).aestronglyMeasurable
    (fun x _=>continuumRealWarpGradCrossCoeff_bound θ σ T M hT hB hτ i j x)
  exact (h0.add h1).add (L2Limit.sum (s:=Finset.univ) (fun j _=>h2 j))

theorem continuumRealWarp_hasH1Gradient (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ T M R : ℝ) (hR : 0<R) (hT : 0≤T) (hM : 0≤M) (hsmall : |σ| * T≤1/2)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0)
    (u : R3→ℂ) (g : Fin 3→R3→ℂ) (h : HasH1Gradient u g)
    (hum : Measurable u) (hgm : ∀ i,Measurable (g i)) :
    HasH1Gradient (continuumRealWarp θ σ u) (continuumRealWarpGradient θ σ u g) := by
  obtain ⟨f,hf,hfu,hfg,-⟩ := h.exists_smoothing
  have hL := continuumRealWarp_limit hfu (fun k=>(hf k).continuous.measurable) hum θ hθ σ T M R hR hT hM hsmall hB hτ hflat
  have hG (i : Fin 3) := continuumRealWarpGradient_limit hfu (fun k=>(hf k).continuous.measurable) hum hfg
    (fun k j=>(contDiff_partialDeriv (hf k) j).continuous.measurable) hgm θ hθ σ T M R hR hT hM hsmall hB hτ hflat i
  have hWeak : ∀ k,HasH1Gradient (continuumRealWarp θ σ (f k)) (continuumRealWarpGradient θ σ (f k) (fun i=>partialDeriv i (f k))) := by
    intro k
    have hs := continuumRealWarp_smooth θ hθ σ R hR hflat (f k) (hf k)
    refine ⟨hL.memLp k,fun i=>(hG i).memLp k,?_⟩
    have hEq : continuumRealWarpGradient θ σ (f k) (fun i=>partialDeriv i (f k))=
        fun i=>partialDeriv i (continuumRealWarp θ σ (f k)) := by
      funext i x
      exact continuumRealWarpGradient_classical θ hθ σ R hR hflat (f k) (hf k) i x
    rw [hEq]
    exact hasWeakGradient_of_contDiff hs
  exact HasH1Gradient.of_limit hWeak hL hG

end MolecularGround
