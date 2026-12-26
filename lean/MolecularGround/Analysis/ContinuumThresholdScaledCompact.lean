module
public import MolecularGround.Analysis.ContinuumThresholdUnitCompact
public import MolecularGround.Analysis.ContinuumThresholdBaseScale
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuumThresholdScaledPair (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (d : ℝ→ℂ) (v : H) (k : R3→ℂ) (c : ℂ) :
    (∫ x,d ‖x‖*J none (c • v) x*k x)=c*(∫ x,d ‖x‖*J none v x*k x) := by
  rw [←integral_const_mul,map_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c (J none v)] with x hx
  rw [hx,Pi.smul_apply,smul_eq_mul]
  ring

/-- The unweighted exterior estimate together with convergence of
all analytic test matrix elements gives convergence in the threshold norm.
The argument normalizes any violating subsequence, then uses the compact
higher-moment contradiction. -/
theorem continuumThresholdScaledCompact
    (hLC : LocalCompactness) (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i=>J (some i) u))
    (v : ℕ→H) (e r : ℕ→ℝ) (he : ∀ n,0≤e n)
    (hMI : ∀ n,Integrable (continuumWeightedMassDensity J (fun _=>0) (e n) (v n)))
    (L C : ℝ) (hC : 0<C) (hrp : ∀ n,0≤r n) (hr : Tendsto r atTop (𝓝 0))
    (hBasic : ∀ n,continuumWeightedXNorm J (fun _=>0) (e n) (v n)≤C*(r n+‖continuumBallMultiplier L (J none (v n))‖))
    (θ : ℝ→ℝ) (hθ : Continuous θ) (R : ℝ) (hR : 1≤R)
    (d : ℝ→ℂ) (hd : Measurable d) (D : ℝ) (hD : 0≤D)
    (hdb : ∀ s,‖d s‖≤D) (hdne : ∀ s>R,d s≠0) (hdin : ∀ s≤R,d s=1)
    (hMom : ∀ m : ℕ,3 ≤ m → ∀ S : Set ContinuumSphere,MeasurableSet S →
      Tendsto (fun n=>∫ x,d ‖x‖*J none (v n) x*continuumMomentPhysicalTail θ m R S x) atTop (𝓝 0))
    (hInner : ∀ k : R3→ℂ,MemLp k 2 volume → (∀ x,R<‖x‖ → k x=0) →
      Tendsto (fun n=>∫ x,d ‖x‖*J none (v n) x*k x) atTop (𝓝 0)) :
    Tendsto (fun n=>continuumWeightedXNorm J (fun _=>0) (e n) (v n)) atTop (𝓝 0) := by
  let X := fun n=>continuumWeightedXNorm J (fun _=>0) (e n) (v n)
  have hX (n : ℕ) : 0≤X n := Real.sqrt_nonneg _
  apply tendsto_order.2
  refine ⟨fun a ha=>Eventually.of_forall (fun n=>ha.trans_le (hX n)),?_⟩
  intro ε hε
  by_contra hbad
  have hMany (N : ℕ) : ∃ n≥N, ε≤X n := by
    by_contra hn
    apply hbad
    apply eventually_atTop.2
    refine ⟨N,fun n hnN=>?_⟩
    exact lt_of_not_ge (fun h=>hn ⟨n,hnN,h⟩)
  choose φ hφ hφX using hMany
  have hφt : Tendsto φ atTop atTop := tendsto_atTop.2 (fun b=>(eventually_ge_atTop b).mono (fun n hn=>hn.trans (hφ n)))
  let c := fun n=>(((X (φ n))⁻¹:ℝ):ℂ)
  let w := fun n=>c n • v (φ n)
  have hcn (n : ℕ) : ‖c n‖=(X (φ n))⁻¹ := by
    unfold c
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (hX _))]
  have hcb (n : ℕ) : ‖c n‖≤ε⁻¹ := by
    rw [hcn]
    exact (inv_le_inv₀ (hε.trans_le (hφX n)) hε).2 (hφX n)
  have hScale (n : ℕ) := continuumThresholdBaseNorm_smul J hG (e (φ n)) (he _) (v (φ n)) (c n) (hMI _)
  have hUnit (n : ℕ) : continuumWeightedXNorm J (fun _=>0) (e (φ n)) (w n)=1 := by
    rw [show w n=c n • v (φ n) from rfl,(hScale n).2,hcn]
    exact inv_mul_cancel₀ (hε.trans_le (hφX n)).ne'
  let r' := fun n=>‖c n‖*r (φ n)
  have hr' : Tendsto r' atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>mul_nonneg (norm_nonneg _) (hrp _))
      (fun n=>mul_le_mul_of_nonneg_right (hcb n) (hrp _))
    simpa using (hr.comp hφt).const_mul ε⁻¹
  have hb (n : ℕ) : 1≤C*(r' n+‖continuumBallMultiplier L (J none (w n))‖) := by
    have h := mul_le_mul_of_nonneg_left (hBasic (φ n)) (norm_nonneg (c n))
    have hleft : ‖c n‖*X (φ n)=1 := by rw [hcn,inv_mul_cancel₀ (hε.trans_le (hφX n)).ne']
    change ‖c n‖*X (φ n)≤_ at h
    rw [hleft] at h
    dsimp [r',w]
    rw [map_smul,map_smul,norm_smul]
    nlinarith only [h]
  have hPair (k : R3→ℂ)
      (hk : Tendsto (fun n=>∫ x,d ‖x‖*J none (v n) x*k x) atTop (𝓝 0)) :
      Tendsto (fun n=>∫ x,d ‖x‖*J none (w n) x*k x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n=>ε⁻¹*‖∫ x,d ‖x‖*J none (v (φ n)) x*k x‖) atTop (𝓝 0) := by simpa using ((hk.comp hφt).norm.const_mul ε⁻¹)
    apply squeeze_zero_norm (fun n=>?_) hlim
    rw [show w n=c n • v (φ n) from rfl,continuumThresholdScaledPair,norm_mul]
    exact mul_le_mul_of_nonneg_right (hcb n) (norm_nonneg _)
  exact continuumThresholdUnitCompact hLC J hG w (e∘φ) r' (fun n=>he _) (fun n=>(hScale n).1) hUnit L C hC hr' hb
    θ hθ R hR d hd D hD hdb hdne hdin (fun m hm S hS=>hPair _ (hMom m hm S hS))
    (fun k hk hk0=>hPair _ (hInner k hk hk0))

end MolecularGround
