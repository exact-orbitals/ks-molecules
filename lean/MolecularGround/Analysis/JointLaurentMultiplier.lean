module
public import MolecularGround.Analysis.GeometricPowerSeries
open Filter Topology Metric
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Angular and radial parts are the two norm-one projections in the
max-norm product. -/
def jointProj (b : Bool) : (E×ℝ) →L[ℝ] (E×ℝ) :=
  if b then (0 : (E×ℝ)→L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E ℝ)
  else (ContinuousLinearMap.fst ℝ E ℝ).prod (0 : (E×ℝ)→L[ℝ] ℝ)

lemma jointProj_apply (b : Bool) (x : E×ℝ) :
    jointProj b x=if b then (0,x.2) else (x.1,0) := by
  cases b <;> simp [jointProj]

lemma jointProj_norm (b : Bool) : ‖(jointProj b : (E×ℝ)→L[ℝ] (E×ℝ))‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [jointProj_apply]
  cases b <;> simp [Prod.norm_def,le_max_left,le_max_right]

/-- The radial degree of a multilinear component. The remaining slots
carry the angular increment. -/
def radialDegree {n : ℕ} (b : Fin n→Bool) : ℕ :=
  (Finset.univ.filter fun i=>b i=true).card

/-- Apply a bounded multiplier depending on the RADIAL Taylor degree,
not the total degree. This is useful for the Laurent-log primitive,
whose denominator depends on the radial exponent alone. -/
def jointRadialMultiplier (p : FormalMultilinearSeries ℝ (E×ℝ) F) (w : ℕ→ℝ) :
    FormalMultilinearSeries ℝ (E×ℝ) F :=
  fun n=>∑ b : Fin n→Bool, w (radialDegree b) •
    (p n).compContinuousLinearMap (fun i=>jointProj (b i))

lemma jointRadialMultiplier_norm (p : FormalMultilinearSeries ℝ (E×ℝ) F)
    (w : ℕ→ℝ) {M : ℝ} (hM : 0≤M) (hw : ∀ k,|w k|≤M) (n : ℕ) :
    ‖jointRadialMultiplier p w n‖≤(2:ℝ)^n*M*‖p n‖ := by
  unfold jointRadialMultiplier
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b : Fin n→Bool,M*‖p n‖ := by
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_smul,Real.norm_eq_abs]
      have hprod : ∏ i : Fin n,‖(jointProj (b i):(E×ℝ)→L[ℝ](E×ℝ))‖≤1 := by
        calc
          _ ≤ ∏ _ : Fin n,(1:ℝ) := Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun i _=>jointProj_norm (b i))
          _ = _ := by simp
      have hc := (ContinuousMultilinearMap.norm_compContinuousLinearMap_le (p n)
        (fun i=>jointProj (b i))).trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
      exact mul_le_mul (hw _) hc (norm_nonneg _) hM
    _ = _ := by simp [Fintype.card_fun]; ring

end MolecularGround
