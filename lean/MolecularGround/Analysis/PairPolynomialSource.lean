module
public import MolecularGround.Analysis.PairPolynomialWeight
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace ExteriorWeight

/-- A finite sum of polynomially bounded multipliers of known pair
coefficients. The multiplier bound permits any polynomial degree. -/
structure IsPolynomialPairSource {ι : Type*} (I : Finset ι)
    (u : ι → Config 2 → ℂ) (f : Config 2 → ℂ) where
  multiplier : ι → Config 2 → ℂ
  measurable : ∀ i ∈ I, AEStronglyMeasurable (multiplier i) volume
  bound : ∀ i ∈ I, ∃ C≥0, ∃ p : ℕ, ∀ x,
    ‖multiplier i x‖ ≤ C*(1+‖pos x 0‖+‖pos x 1‖)^p
  eq_sum : f =ᵐ[volume] fun x => ∑ i ∈ I, multiplier i x * u i x

/-- A uniform second-electron margin survives every finite polynomial source
combination, with the full first-electron rate still approached from below.
There is no requirement of a positive infimum over infinitely many grades. -/
theorem IsPolynomialPairSource.memLp_below {ι : Type*} {I : Finset ι}
    {u : ι → Config 2 → ℂ} {f : Config 2 → ℂ}
    (hf : IsPolynomialPairSource I u f) {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hu : ∀ i ∈ I, MemLp (u i) 2 volume)
    (hw : ∀ i ∈ I, ∀ t, 0 ≤ t → t < d →
      MemLp (fun x => jointWeight t b x • u i x) 2 volume) :
    ∀ t, 0 ≤ t → t < d →
      MemLp (fun x => jointWeight t (b/2) x • f x) 2 volume := by
  intro t ht htd
  let ε := min ((d-t)/2) (b/2)
  have hε : 0 < ε := by dsimp [ε]; exact lt_min (by linarith) (by linarith)
  have hεt : t+ε < d := by
    have h := min_le_left ((d-t)/2) (b/2)
    dsimp [ε]
    linarith
  have hεb : b/2+ε ≤ b := by
    have h := min_le_right ((d-t)/2) (b/2)
    dsimp [ε]
    linarith
  have hterm (i : ι) (hi : i∈I) :
      MemLp (fun x => jointWeight t (b/2) x • (hf.multiplier i x * u i x)) 2 volume := by
    obtain ⟨C,hC,p,hP⟩ := hf.bound i hi
    apply memLp_jointWeight_polynomial_mul hε (hu i hi) (hf.measurable i hi) hC hP
    refine (hw i hi (t+ε) (by linarith) hεt).mono ?_ (ae_of_all _ fun x => ?_)
    · exact (Real.continuous_exp.comp (((continuous_pos (0:Fin 2)).norm.const_mul
        (t+ε)).add ((continuous_pos (1:Fin 2)).norm.const_mul (b/2+ε)))).aestronglyMeasurable.smul
        (hu i hi).aestronglyMeasurable
    · simp only [jointWeight,norm_smul,Real.norm_eq_abs,Real.abs_exp]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hεb (norm_nonneg _)))) (norm_nonneg _)
  have hs := memLp_finsetSum I hterm
  apply hs.ae_eq
  filter_upwards [hf.eq_sum] with x hx
  rw [hx,Finset.smul_sum]

end ExteriorWeight
end MolecularGround
