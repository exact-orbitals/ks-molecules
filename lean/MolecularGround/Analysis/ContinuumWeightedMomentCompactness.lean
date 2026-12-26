module
public import MolecularGround.Analysis.ContinuumWeightedLocalCompactnessScaled
public import MolecularGround.Analysis.ContinuumWeightedTestGenerators
public import MolecularGround.Analysis.ContinuumLocalToWeakL2
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Compactness combined with the higher exterior moments: every sequence
with bounded gradient and inverse-radius mass and vanishing analytic-source
matrix elements has vanishing local square mass. -/
theorem continuumWeightedMoment_local_zero
    (hLC : LocalCompactness) (f : ℕ → R3 → ℂ) (g : ℕ → Fin 3 → R3 → ℂ)
    (hG : ∀ n,HasH1Gradient (f n) (g n)) (B : ℝ) (hB : 0≤B)
    (hMass : ∀ n,(∫ x,‖f n x‖^2/‖x‖)≤B)
    (hMassI : ∀ n,Integrable (fun x=>‖f n x‖^2/‖x‖))
    (hGrad : ∀ n i,(∫ x,‖g n i x‖^2)≤B)
    (θ : ℝ → ℝ) (hθ : Continuous θ) (R : ℝ) (hR : 1≤R)
    (d : ℝ → ℂ) (hd : Measurable d) (C : ℝ) (hC : 0≤C)
    (hD : ∀ r,‖d r‖≤C) (hdne : ∀ r>R,d r≠0) (hdin : ∀ r≤R,d r=1)
    (hMom : ∀ m : ℕ,3 ≤ m → ∀ S : Set ContinuumSphere,MeasurableSet S →
      Tendsto (fun n=>∫ x,d ‖x‖*f n x*continuumMomentPhysicalTail θ m R S x) atTop (𝓝 0))
    (hInner : ∀ k : R3 → ℂ,MemLp k 2 volume → (∀ x,R<‖x‖ → k x=0) →
      Tendsto (fun n=>∫ x,d ‖x‖*f n x*k x) atTop (𝓝 0))
    (L ε : ℝ) (hε : 0<ε)
    (hLocal : ∀ n, ε ≤ ∫ x in ball (0:R3) L,‖f n x‖^2) : False := by
  obtain ⟨φ,u,W,hφ,hW,huW,hBound,hu,hS,hU⟩ := continuumWeightedLocalCompactness_scaled hLC f g hG B hB hMass hMassI hGrad
  let F := fun n x=>continuumLocalCompactWeight x • f (φ n) x
  have hF (n : ℕ) : MemLp (F n) 2 volume := ((hG (φ n)).mul continuumLocalCompactWeight_isBoundedSmooth).memLp
  have hNF (n : ℕ) : ‖(hF n).toLp _‖ ≤ Real.sqrt (10*B) := by
    rw [Lp.norm_toLp]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBound n)
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
  have hPair (k : R3→ℂ) (hk : MemLp (fun x=>(1+‖x‖^2) • k x) 2 volume) :
      Tendsto (fun n=>∫ x,d ‖x‖*f (φ n) x*k x) atTop (𝓝 (∫ x,d ‖x‖*u x*k x)) := by
    let test := fun x : R3=>star (d ‖x‖*((1+‖x‖^2) • k x))
    have ht : MemLp test 2 volume := by
      apply hk.of_le_mul (c:=C)
        (((hd.comp measurable_norm).aestronglyMeasurable.mul hk.aestronglyMeasurable).star)
      filter_upwards [] with x
      change ‖star (d ‖x‖*((1+‖x‖^2) • k x))‖ ≤ C*‖(1+‖x‖^2) • k x‖
      rw [norm_star,norm_mul]
      exact mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)
    have h := continuumLocalToWeakL2 F W hF hW (Real.sqrt (10*B)) (Real.sqrt_nonneg _) hNF hS test ht
    have he (n : ℕ) : (∫ x,star (test x)*F n x) = ∫ x,d ‖x‖*f (φ n) x*k x := by
      apply integral_congr_ae
      filter_upwards [] with x
      unfold test F continuumLocalCompactWeight
      rw [star_star,Algebra.smul_def,Algebra.smul_def]
      push_cast
      have hp : (1+((‖x‖:ℝ):ℂ)^2)≠0 := by exact_mod_cast (show (1+‖x‖^2:ℝ)≠0 by positivity)
      field_simp [hp]
    have heU : (∫ x,star (test x)*W x) = ∫ x,d ‖x‖*u x*k x := by
      apply integral_congr_ae
      filter_upwards [] with x
      unfold test
      rw [huW,star_star]
      dsimp only
      simp only [Algebra.smul_def]
      ring
    simpa only [he,heU] using h
  have hNorm : MemLp (continuumMomentWeightedNormalize θ R u) 2 volume := by
    rw [huW]
    exact continuumMomentWeightedNormalize_scaled_memLp θ hθ R hR W hW
  have hz : u=ᵐ[volume] 0 := by
    apply continuumWeightedMoment_density_of_normalized_memLp θ hθ R hR u hNorm d hd C hC hD hdne hdin
    · intro m hm S hS'
      have hp := (continuumMomentPhysicalTail_polynomial_memLp θ hθ R hR m hm S hS').1
      exact tendsto_nhds_unique (hPair _ hp) ((hMom m hm S hS').comp hφ.tendsto_atTop)
    · intro k hk hk0
      have hp := (continuumInnerTest_polynomial_memLp R (by linarith) k hk (Eventually.of_forall hk0)).1
      exact tendsto_nhds_unique (hPair _ hp) ((hInner k hk hk0).comp hφ.tendsto_atTop)
  have hZ : Tendsto (fun n=>∫ x in ball (0:R3) L,‖f (φ n) x‖^2) atTop (𝓝 0) := by
    apply (hU L).congr
    intro n
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hz] with x hx
    change u x=0 at hx
    rw [hx,sub_zero]
  exact hε.not_ge (ge_of_tendsto hZ (Eventually.of_forall (fun n=>hLocal (φ n))))

end MolecularGround
