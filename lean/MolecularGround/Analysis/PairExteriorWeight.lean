module
public import MolecularGround.Analysis.PairWeight
public import MolecularGround.Analysis.WeightedEnergy
public import MolecularGround.Analysis.Limits
open MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace ExteriorWeight

variable {t b s : ℝ}

def jointWeight (t b : ℝ) (x : Config 2) : ℝ :=
  Real.exp (t * ‖pos x 0‖ + b * ‖pos x 1‖)

lemma jointWeight_pos (t b : ℝ) (x : Config 2) : 0 < jointWeight t b x := Real.exp_pos _

lemma pairWeight_le_joint (ht : 0 ≤ t) (hb : 0 ≤ b) (hs : 0 ≤ s) (x : Config 2) :
    pairWeight t b s x ≤ Real.exp (t+b)*jointWeight t b x := by
  unfold pairWeight jointWeight
  calc _ ≤ (Real.exp t*Real.exp (t*‖pos x 0‖))*(Real.exp b*Real.exp (b*‖pos x 1‖)) :=
          mul_le_mul (weight_le ht hs _) (weight_le hb hs _) (weight_pos _ _ _).le (by positivity)
       _ = _ := by rw [Real.exp_add,Real.exp_add]; ring

lemma integral_pairWeight_le_joint {f : Config 2→ℂ} (ht : 0 ≤ t) (hb : 0 ≤ b) (hs : 0 < s)
    (hf : MemLp f 2 volume) (hj : MemLp (fun x => jointWeight t b x • f x) 2 volume) :
    ∫ x, ‖pairWeight t b s x • f x‖^2 ≤
      Real.exp (t+b)^2 * ∫ x, ‖jointWeight t b x • f x‖^2 := by
  rw [← integral_const_mul]
  refine integral_mono (((isBoundedSmooth_pairWeight ht hb hs).memLp hf).integrable_norm_pow two_ne_zero)
    ((hj.integrable_norm_pow two_ne_zero).const_mul _) fun x => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (pairWeight_pos _ _ _ _),abs_of_pos (jointWeight_pos _ _ _)]
  calc _ ≤ (Real.exp (t+b)*jointWeight t b x)*‖f x‖ :=
    mul_le_mul_of_nonneg_right (pairWeight_le_joint ht hb hs.le x) (norm_nonneg _)
       _ = _ := by ring

lemma integral_pairWeight_near_zero {f : Config 2→ℂ} {R : ℝ}
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hs : 0 < s) (hf : MemLp f 2 volume)
    (hm : MemLp (fun x => Real.exp (b*‖pos x 1‖) • f x) 2 volume) :
    ∫ x in {x : Config 2 | ‖pos x 0‖<R}, ‖pairWeight t b s x • f x‖^2 ≤
      Real.exp (t+b+t*|R|)^2 * ∫ x, ‖Real.exp (b*‖pos x 1‖) • f x‖^2 := by
  have hmeas : MeasurableSet {x : Config 2 | ‖pos x 0‖<R} :=
    measurableSet_lt (continuous_pos _).norm.measurable measurable_const
  rw [← integral_indicator hmeas,← integral_const_mul]
  refine integral_mono ((((isBoundedSmooth_pairWeight ht hb hs).memLp hf).integrable_norm_pow two_ne_zero).indicator hmeas)
    ((hm.integrable_norm_pow two_ne_zero).const_mul _) fun x => ?_
  by_cases hx : ‖pos x 0‖<R
  · simp only [Set.indicator_of_mem (show x ∈ {x : Config 2 | ‖pos x 0‖<R} from hx)]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (pairWeight_pos _ _ _ _),Real.abs_exp]
    have h1 := pairWeight_le_joint ht hb hs.le x
    have h2 : Real.exp (t+b)*jointWeight t b x ≤
        Real.exp (t+b+t*|R|)*Real.exp (b*‖pos x 1‖) := by
      rw [jointWeight,← Real.exp_add,← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hx.le.trans (le_abs_self R)) ht])
    exact (mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)).trans_eq (by ring)
  · rw [Set.indicator_of_notMem (show x ∉ {x : Config 2 | ‖pos x 0‖<R} from hx)]
    positivity

lemma integral_pairWeight_near_one {f : Config 2→ℂ} {R : ℝ}
    (ht : 0 ≤ t) (hb : 0 ≤ b) (hs : 0 < s) (hf : MemLp f 2 volume)
    (hm : MemLp (fun x => Real.exp (t*‖pos x 0‖) • f x) 2 volume) :
    ∫ x in {x : Config 2 | ‖pos x 1‖<R}, ‖pairWeight t b s x • f x‖^2 ≤
      Real.exp (t+b+b*|R|)^2 * ∫ x, ‖Real.exp (t*‖pos x 0‖) • f x‖^2 := by
  have hmeas : MeasurableSet {x : Config 2 | ‖pos x 1‖<R} :=
    measurableSet_lt (continuous_pos _).norm.measurable measurable_const
  rw [← integral_indicator hmeas,← integral_const_mul]
  refine integral_mono ((((isBoundedSmooth_pairWeight ht hb hs).memLp hf).integrable_norm_pow two_ne_zero).indicator hmeas)
    ((hm.integrable_norm_pow two_ne_zero).const_mul _) fun x => ?_
  by_cases hx : ‖pos x 1‖<R
  · simp only [Set.indicator_of_mem (show x ∈ {x : Config 2 | ‖pos x 1‖<R} from hx)]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (pairWeight_pos _ _ _ _),Real.abs_exp]
    have h1 := pairWeight_le_joint ht hb hs.le x
    have h2 : Real.exp (t+b)*jointWeight t b x ≤
        Real.exp (t+b+b*|R|)*Real.exp (t*‖pos x 0‖) := by
      rw [jointWeight,← Real.exp_add,← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hx.le.trans (le_abs_self R)) hb])
    exact (mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)).trans_eq (by ring)
  · rw [Set.indicator_of_notMem (show x ∉ {x : Config 2 | ‖pos x 1‖<R} from hx)]
    positivity

/-- The product cutoffs give uniform control of the weighted mass and gradient. -/
theorem exists_pairWeight_bound (mol : Molecule) {L : ℝ} (ht : 0≤t) (hb : 0≤b)
    (h : (t^2+b^2)/2 < -L)
    {u l : Config 2→ℂ} {g : Fin 2 × Fin 3 → Config 2→ℂ}
    (hu : HasH2Laplacian u g l)
    (h0 : MemLp (fun x => Real.exp (t*‖pos x 0‖) • u x) 2 volume)
    (h1 : MemLp (fun x => Real.exp (b*‖pos x 1‖) • u x) 2 volume)
    (hr : MemLp (fun x => jointWeight t b x • mol.shifted L u l x) 2 volume) :
    ∃ A : ℝ, ∀ s > 0, (∑ i, ∫ x, ‖mulGradient (pairWeight t b s) u g i x‖^2) +
      ∫ x, ‖pairWeight t b s x • u x‖^2 ≤ A := by
  let τ := Real.sqrt (t^2+b^2)
  have hτ : τ^2 = t^2+b^2 := Real.sq_sqrt (by positivity)
  obtain ⟨C,R,hC,hest⟩ := exists_multi_exterior_estimate mol 2 (t:=τ) (L:=L) (by rw [hτ]; exact h)
  let J := Real.exp (t+b)^2*(∫ x, ‖jointWeight t b x • mol.shifted L u l x‖^2) +
    Real.exp (t+b+t*|R|)^2*(∫ x, ‖Real.exp (b*‖pos x 1‖) • u x‖^2) +
    Real.exp (t+b+b*|R|)^2*(∫ x, ‖Real.exp (t*‖pos x 0‖) • u x‖^2)
  have hu0 := hu.hasH1Gradient.memLp
  refine ⟨C*J,fun s hs => ?_⟩
  have ha := isBoundedSmooth_pairWeight ht hb hs
  have hd := sum_sq_partialDeriv_pairWeight_le ht hb hs
  have hest' := hest hu ha (by simpa only [hτ] using hd)
  have hS := integral_pairWeight_le_joint ht hb hs (hu.memLp_shifted (mol:=mol) (E:=L)) hr
  have hN0 := integral_pairWeight_near_zero (R:=R) ht hb hs hu0 h1
  have hN1 := integral_pairWeight_near_one (R:=R) ht hb hs hu0 h0
  rw [Fin.sum_univ_two] at hest'
  exact hest'.trans
    (mul_le_mul_of_nonneg_left (by simpa only [J,add_assoc] using add_le_add hS (add_le_add hN0 hN1)) hC)

lemma memLp_jointWeight_of_bounded {f : Config 2→ℂ} (ht : 0≤t) (hb : 0≤b)
    (hf : MemLp f 2 volume) {A : ℝ}
    (hbound : ∀ s > 0, ∫ x, ‖pairWeight t b s x • f x‖^2 ≤ A) :
    MemLp (fun x => jointWeight t b x • f x) 2 volume := by
  have hs (k : ℕ) : (0:ℝ)<1/(k+1) := by positivity
  obtain ⟨hlim,-⟩ := memLp_of_tendsto
    (fun k => (isBoundedSmooth_pairWeight ht hb (hs k)).memLp hf)
    (ae_of_all _ fun x => ((tendsto_weight t (pos x 0)).mul (tendsto_weight b (pos x 1))).smul_const (f x))
    (fun k => hbound _ (hs k))
  refine hlim.mono ((by exact Real.continuous_exp.comp (((continuous_pos (0:Fin 2)).norm.const_mul t).add ((continuous_pos (1:Fin 2)).norm.const_mul b)) : Continuous (jointWeight t b)).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, Real.abs_exp,abs_of_pos (jointWeight_pos _ _ _)]
  rw [← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold jointWeight
  exact Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left (norm_le_bracket _) ht)
    (mul_le_mul_of_nonneg_left (norm_le_bracket _) hb))

/-- Global weighted estimate for a pair from its two marginal weights and the weighted
source. No angular partition is needed. -/
theorem memLp_pairWeight (mol : Molecule) {L : ℝ} (ht : 0≤t) (hb : 0≤b)
    (h : (t^2+b^2)/2 < -L)
    {u l : Config 2→ℂ} {g : Fin 2 × Fin 3 → Config 2→ℂ}
    (hu : HasH2Laplacian u g l)
    (h0 : MemLp (fun x => Real.exp (t*‖pos x 0‖) • u x) 2 volume)
    (h1 : MemLp (fun x => Real.exp (b*‖pos x 1‖) • u x) 2 volume)
    (hr : MemLp (fun x => jointWeight t b x • mol.shifted L u l x) 2 volume) :
    MemLp (fun x => jointWeight t b x • u x) 2 volume := by
  obtain ⟨A,hA⟩ := exists_pairWeight_bound mol ht hb h hu h0 h1 hr
  exact memLp_jointWeight_of_bounded ht hb hu.hasH1Gradient.memLp fun s hs =>
    (le_add_of_nonneg_left (by positivity : 0 ≤ ∑ i, ∫ x, ‖mulGradient (pairWeight t b s) u g i x‖^2)).trans (hA s hs)

/-- The same argument controls the Coulomb multiplication and hence the weighted
Laplacian, without an additional loss of exponential rate. -/
theorem memLp_pairWeight_laplacian (mol : Molecule) {L : ℝ} (ht : 0≤t) (hb : 0≤b)
    (h : (t^2+b^2)/2 < -L)
    {u l : Config 2→ℂ} {g : Fin 2 × Fin 3 → Config 2→ℂ}
    (hu : HasH2Laplacian u g l)
    (h0 : MemLp (fun x => Real.exp (t*‖pos x 0‖) • u x) 2 volume)
    (h1 : MemLp (fun x => Real.exp (b*‖pos x 1‖) • u x) 2 volume)
    (hr : MemLp (fun x => jointWeight t b x • mol.shifted L u l x) 2 volume) :
    MemLp (fun x => jointWeight t b x • l x) 2 volume := by
  obtain ⟨A,hA⟩ := exists_pairWeight_bound mol ht hb h hu h0 h1 hr
  obtain ⟨B,hB,hV⟩ := exists_coulomb_bound mol 2
  have hu' := memLp_pairWeight mol ht hb h hu h0 h1 hr
  have hVu : MemLp (fun x => jointWeight t b x • mol.coulombEnergy x • u x) 2 volume := by
    refine memLp_jointWeight_of_bounded ht hb (hu.hasH1Gradient.memLp_coulombEnergy_smul (mol:=mol)) (A:=B*A) fun s hs => ?_
    have hw := hu.hasH1Gradient.mul (isBoundedSmooth_pairWeight ht hb hs)
    have hv := hV _ _ hw
    have hM : 0 ≤ ∫ x, ‖pairWeight t b s x • u x‖^2 := by positivity
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).le.trans
      (hv.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hM).trans (hA s hs)) hB))
    rw [smul_comm (pairWeight t b s x) (mol.coulombEnergy x)]
  refine (((hVu.sub (hu'.const_smul L)).sub hr).const_smul (2:ℝ)).ae_eq (ae_of_all _ fun x => ?_)
  simp only [Molecule.shifted,Pi.smul_apply,Pi.sub_apply]
  module

end ExteriorWeight
end MolecularGround
