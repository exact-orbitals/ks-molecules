module
public import MolecularGround.Analysis.ContinuumThresholdBaseNorm
public import MolecularGround.Analysis.ContinuumWeightedMomentCompactness
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A normalized sequence of H¹ fields satisfying the exterior
estimate cannot have both vanishing weighted residual and all vanishing
analytic-source matrix elements. -/
theorem continuumThresholdUnitCompact
    (hLC : LocalCompactness) (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i=>J (some i) u))
    (v : ℕ→H) (e r : ℕ→ℝ) (he : ∀ n,0≤e n)
    (hMI : ∀ n,Integrable (continuumWeightedMassDensity J (fun _=>0) (e n) (v n)))
    (hUnit : ∀ n,continuumWeightedXNorm J (fun _=>0) (e n) (v n)=1)
    (L C : ℝ) (hC : 0<C) (hr : Tendsto r atTop (𝓝 0))
    (hBasic : ∀ n,1≤C*(r n+‖continuumBallMultiplier L (J none (v n))‖))
    (θ : ℝ→ℝ) (hθ : Continuous θ) (R : ℝ) (hR : 1≤R)
    (d : ℝ→ℂ) (hd : Measurable d) (D : ℝ) (hD : 0≤D)
    (hdb : ∀ s,‖d s‖≤D) (hdne : ∀ s>R,d s≠0) (hdin : ∀ s≤R,d s=1)
    (hMom : ∀ m : ℕ,3 ≤ m → ∀ S : Set ContinuumSphere,MeasurableSet S →
      Tendsto (fun n=>∫ x,d ‖x‖*J none (v n) x*continuumMomentPhysicalTail θ m R S x) atTop (𝓝 0))
    (hInner : ∀ k : R3→ℂ,MemLp k 2 volume → (∀ x,R<‖x‖ → k x=0) →
      Tendsto (fun n=>∫ x,d ‖x‖*J none (v n) x*k x) atTop (𝓝 0)) : False := by
  have hComponents (n : ℕ) := continuumThresholdBaseNorm_components J hG (e n) (he n) (v n) (hMI n)
  have hMassI (n : ℕ) := (hComponents n).1
  have hNonneg (n : ℕ) : 0≤∫ x,‖J none (v n) x‖^2/‖x‖ := integral_nonneg fun x=>by positivity
  have hComp (n : ℕ) : 1=(∑ i : Fin 3,‖J (some i) (v n)‖^2)+(∫ x,‖J none (v n) x‖^2/‖x‖)+e n*‖J none (v n)‖^2 := by
    have h := (hComponents n).2
    rwa [hUnit n,one_pow] at h
  have hSum (n : ℕ) : 0≤∑ i : Fin 3,‖J (some i) (v n)‖^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hMass (n : ℕ) : (∫ x,‖J none (v n) x‖^2/‖x‖)≤1 := by
    linarith [hComp n,hSum n,mul_nonneg (he n) (sq_nonneg ‖J none (v n)‖)]
  have hGrad (n : ℕ) (i : Fin 3) : (∫ x,‖J (some i) (v n) x‖^2)≤1 := by
    rw [←toReal_eLpNorm_sq (Lp.memLp (J (some i) (v n)))]
    change ‖J (some i) (v n)‖^2≤1
    have h := Finset.single_le_sum (f:=fun i : Fin 3=>‖J (some i) (v n)‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
    linarith [hComp n,hNonneg n,mul_nonneg (he n) (sq_nonneg ‖J none (v n)‖)]
  have hSmall : ∀ᶠ n in atTop,r n<1/(2*C) := (tendsto_order.1 hr).2 _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hSmall
  let φ := fun n : ℕ=>n+N
  have hφ : Tendsto φ atTop atTop := (strictMono_nat_of_lt_succ (by intro n;dsimp [φ];omega)).tendsto_atTop
  have hLocal (n : ℕ) : (1/(2*C))^2≤∫ x in ball (0:R3) L,‖J none (v (φ n)) x‖^2 := by
    have hn := hN (φ n) (by dsimp [φ];omega)
    have hv := hBasic (φ n)
    have hmul : C*r (φ n)<1/2 := by
      have hh := mul_lt_mul_of_pos_left hn hC
      have heq : C*(1/(2*C))=1/2 := by field_simp
      rw [heq] at hh
      exact hh
    have hlow : 1/(2*C) ≤ ‖continuumBallMultiplier L (J none (v (φ n)))‖ := by
      apply (div_le_iff₀ (by positivity : 0<2*C)).2
      nlinarith only [hv,hmul]
    rw [←continuumBallMultiplier_normSq]
    exact pow_le_pow_left₀ (by positivity) hlow 2
  apply continuumWeightedMoment_local_zero hLC (fun n=>J none (v (φ n)))
    (fun n i=>J (some i) (v (φ n))) (fun n=>hG _) 1 (by norm_num)
    (fun n=>hMass _) (fun n=>hMassI _) (fun n i=>hGrad _ i) θ hθ R hR d hd D hD hdb hdne hdin
    (fun m hm S hS=>(hMom m hm S hS).comp hφ)
    (fun k hk hk0=>(hInner k hk hk0).comp hφ)
    L ((1/(2*C))^2) (by positivity) hLocal

end MolecularGround
