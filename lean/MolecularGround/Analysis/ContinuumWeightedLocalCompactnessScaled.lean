module
public import MolecularGround.Analysis.ContinuumWeightedLocalCompactness
open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff InnerProductSpace Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumWeightedLocalCompactness_scaled
    (hLC : LocalCompactness) (f : ℕ → R3 → ℂ) (g : ℕ → Fin 3 → R3 → ℂ)
    (hG : ∀ n, HasH1Gradient (f n) (g n)) (B : ℝ) (hB : 0≤B)
    (hMass : ∀ n, (∫ x,‖f n x‖^2/‖x‖)≤B)
    (hMassI : ∀ n, Integrable (fun x => ‖f n x‖^2/‖x‖))
    (hGrad : ∀ n i, (∫ x,‖g n i x‖^2)≤B) :
    ∃ (φ : ℕ → ℕ) (u W : R3 → ℂ), StrictMono φ ∧ MemLp W 2 volume ∧
      u=(fun x=>(1+‖x‖^2) • W x) ∧
      (∀ n, eLpNorm (fun x=>continuumLocalCompactWeight x • f (φ n) x) 2 volume ≤
        ENNReal.ofReal (Real.sqrt (10*B))) ∧
      (∀ R : ℝ, MemLp u 2 (volume.restrict (ball 0 R))) ∧
      (∀ R : ℝ, Tendsto (fun n => ∫ x in ball (0:R3) R,‖(continuumLocalCompactWeight x • f (φ n) x)-W x‖^2) atTop (𝓝 0)) ∧
      ∀ R : ℝ, Tendsto (fun n => ∫ x in ball (0:R3) R,‖f (φ n) x-u x‖^2) atTop (𝓝 0) := by
  let a := continuumLocalCompactWeight
  let F : ℕ → R3 → ℂ := fun n x => a x • f n x
  let G : ℕ → Fin 3 → R3 → ℂ := fun n => mulGradient a (f n) (g n)
  have hFG (n : ℕ) : HasH1Gradient (F n) (G n) := (hG n).mul continuumLocalCompactWeight_isBoundedSmooth
  let C : NNReal := Real.toNNReal (Real.sqrt (10*B))
  have hB' (v : R3 → ℂ) (hv : MemLp v 2 volume) (hb : (∫ x,‖v x‖^2)≤10*B) :
      eLpNorm v 2 volume≤C := by
    rw [← ENNReal.ofReal_toReal hv.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ((toReal_eLpNorm_sq hv).trans_le hb))
  have hFGbound (n : ℕ) : eLpNorm (F n) 2 volume≤C ∧ ∀ i,eLpNorm (G n i) 2 volume≤C := by
    obtain ⟨h1,h2⟩ := continuumLocalCompact_weighted_gradient_bounds (f n) (g n) (hG n) B hB (hMass n) (hMassI n) (hGrad n)
    exact ⟨hB' _ (hFG n).memLp (h1.trans (by linarith)),fun i => hB' _ ((hFG n).memLp_gradient i) (h2 i)⟩
  obtain ⟨φ,v,hφ,hv,hlim⟩ := hLC 3 F G C hFG hFGbound
  let b : R3 → ℝ := fun x => 1+‖x‖^2
  let u : R3 → ℂ := fun x => b x • v x
  have hba (x : R3) : b x*a x=1 := by
    unfold b a continuumLocalCompactWeight
    exact mul_inv_cancel₀ (by positivity)
  have hb (R : ℝ) (x : R3) (hx : x∈ball (0:R3) R) : b x≤1+R^2 := by
    have hr : ‖x‖<R := by simpa [mem_ball,dist_zero_right] using hx
    unfold b
    nlinarith [norm_nonneg x]
  have hbp (x : R3) : 0≤b x := by unfold b;positivity
  have hbm : Measurable b := by unfold b;fun_prop
  have hu (R : ℝ) : MemLp u 2 (volume.restrict (ball 0 R)) := by
    have hvR := hv.restrict (ball (0:R3) R)
    apply hvR.of_le_mul (c:=1+R^2) (hbm.aestronglyMeasurable.smul hvR.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    change ‖b x • v x‖≤_
    rw [norm_smul,Real.norm_of_nonneg (hbp x)]
    exact mul_le_mul_of_nonneg_right (hb R x hx) (norm_nonneg _)
  have hScaled (R : ℝ) : Tendsto (fun n => ∫ x in ball (0:R3) R,‖F (φ n) x-v x‖^2) atTop (𝓝 0) := by
    have hL := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim R)).pow 2
    simp only [ENNReal.toReal_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at hL
    apply hL.congr
    intro n
    exact toReal_eLpNorm_sq (((hFG (φ n)).memLp.sub hv).restrict _)
  refine ⟨φ,u,v,hφ,hv,rfl,?_,hu,hScaled,fun R=>?_⟩
  · intro n
    have h := (hFGbound (φ n)).1
    change eLpNorm (F (φ n)) 2 volume ≤ _
    exact h
  have hL' := hScaled R
  apply squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) _ (by simpa using hL'.const_mul ((1+R^2)^2))
  intro n
  have hfI := (((hG (φ n)).memLp.restrict (ball (0:R3) R)).sub (hu R)).integrable_norm_pow two_ne_zero
  have hFI := (((hFG (φ n)).memLp.sub hv).restrict (ball (0:R3) R)).integrable_norm_pow two_ne_zero
  rw [← integral_const_mul]
  apply integral_mono_ae hfI (hFI.const_mul ((1+R^2)^2))
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have he : f (φ n) x-u x=b x • (F (φ n) x-v x) := by
    unfold u F
    rw [smul_sub,smul_smul,hba,one_smul]
  change ‖f (φ n) x-u x‖^2≤(1+R^2)^2*‖F (φ n) x-v x‖^2
  rw [he,norm_smul,Real.norm_of_nonneg (hbp x),mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hbp x) (hb R x hx) 2) (sq_nonneg _)

end MolecularGround
