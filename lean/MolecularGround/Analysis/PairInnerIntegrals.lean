module
public import MolecularGround.Analysis.PairAlignedSources
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

/-- A continuous complex multiplier of a compact real test can be absorbed
into its locally integrable pairing. -/
lemma IsTest.integrable_mul_smul {q : ℕ} {η : Config q → ℝ} (hη : IsTest η)
    {a u : Config q → ℂ} (ha : Continuous a) (hu : MemLp u 2 volume) :
    Integrable (fun y=>η y • (a y*u y)) := by
  have hηa : Continuous (fun y=> (η y:ℂ)*a y) :=
    (Complex.continuous_ofReal.comp hη.smooth.continuous).mul ha
  have hs : HasCompactSupport (fun y=> (η y:ℂ)*a y) :=
    (hη.compact.comp_left Complex.ofReal_zero).mul_right
  have hI := (hu.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hηa hs
  apply hI.congr
  filter_upwards with y
  simp [Complex.real_smul,smul_eq_mul,mul_assoc]

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

def SecondExpansion.innerCoordinate (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s : ℕ) (l₀ : ℝ) (a : Fin (E.F i s).size) : Config 1 → ℂ :=
  seriesTerm (tagExponent mol 1 slow.rate) ((i.1:ℤ)-(s:ℤ))
    (fun l U=>(E.F i s).factor l U a) l₀

lemma SecondExpansion.innerTerm_eq_sum (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s : ℕ) (l₀ : ℝ) (y : Config 1) :
    E.innerTerm i s l₀ y =
      fun U=>∑ a, E.innerCoordinate i s l₀ a U * (E.F i s).space a y := by
  funext U
  simp only [innerTerm,innerCoordinate,seriesTerm,LogCoefficient.value_eq,
    Finset.smul_sum,smul_mul_assoc]

lemma SecondExpansion.innerCoordinate_smooth (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s : ℕ) (l₀ : ℝ) (a : Fin (E.F i s).size) :
    ContDiffOn ℝ ∞ (E.innerCoordinate i s l₀ a) ({0}ᶜ : Set (Config 1)) := by
  have hγ := isConeExponent_tagExponent mol 1 slow.rate isDirectionCone_single (by decide)
  have h1 : ∀ U∈({0}ᶜ:Set (Config 1)),‖U‖≠0 :=
    fun U hU=>norm_ne_zero_iff.2 (hγ.cone.ne_zero U hU)
  have h2 : ContDiffOn ℝ ∞ (fun U : Config 1=>l₀+Real.log ‖U‖) ({0}ᶜ:Set (Config 1)) :=
    contDiffOn_const.add hγ.cone.contDiffOn_log_norm
  have h3 : ContDiffOn ℝ ∞ (fun U : Config 1=>
      Real.exp (-(l₀*tagExponent mol 1 slow.rate U))*‖U‖^((((i.1:ℤ)-(s:ℤ):ℤ):ℝ) - tagExponent mol 1 slow.rate U))
      ({0}ᶜ:Set (Config 1)) :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hγ.smooth).neg).mul
      (hγ.cone.contDiffOn_norm.rpow (contDiffOn_const.sub hγ.smooth) h1)
  have h4 : ContDiffOn ℝ ∞ (fun U : Config 1=>∑ p : Fin ((E.F i s).logDegree+1),
      ((l₀+Real.log ‖U‖)^(p:ℕ):ℝ) • (E.F i s).coeff a p U) ({0}ᶜ:Set (Config 1)) :=
    ContDiffOn.sum fun p _ => (h2.pow (p:ℕ)).smul ((E.regular i s).smooth a p)
  exact h3.smul h4

lemma SecondExpansion.space_memLp (E : SecondExpansion B W slow) (i : A.FullIndex)
    (s : ℕ) (a : Fin (E.F i s).size) : MemLp ((E.F i s).space a) 2 volume := by
  obtain ⟨w,hw,hH⟩ := (E.regular i s).weight
  obtain ⟨_,g,l,h2,_⟩ := hH a
  exact h2.hasH1Gradient.memLp

lemma SecondExpansion.innerTerm_memLp (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s : ℕ) (l₀ : ℝ) (U : Config 1) :
    MemLp (fun y=>E.innerTerm i s l₀ y U) 2 volume := by
  simp_rw [E.innerTerm_eq_sum]
  exact memLp_finsetSum _ fun a _=>(E.space_memLp i s a).const_mul _

lemma SecondExpansion.tagDifferential_eq_sum (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s p : ℕ) (l₀ : ℝ) (y : Config 1) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) :
    tagDifferential slow.rate p (E.innerTerm i s l₀ y) U =
      ∑ a, tagDifferential slow.rate p (E.innerCoordinate i s l₀ a) U * (E.F i s).space a y := by
  rw [E.innerTerm_eq_sum]
  exact tagDifferential_sum_mul slow.rate p _ isClosed_singleton.isOpen_compl hU
    (fun a _=>E.innerCoordinate_smooth i s l₀ a)

lemma SecondExpansion.tagOperator_integrable (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s p : ℕ) (l₀ : ℝ) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) {η : Config 1 → ℝ} (hη : IsTest η) :
    Integrable (fun y=>η y • mol.tagOperator slow.rate p (pos y) (E.innerTerm i s l₀ y) U) := by
  have hM : Continuous (fun y : Config 1 => (mol.tagMultipole (p-1) U (pos y):ℂ)) := by
    unfold Molecule.tagMultipole
    push_cast
    refine (continuous_finsetSum _ fun a _=> ?_).add continuous_const
    refine (continuous_finsetSum _ fun j _ => ?_).sub continuous_const
    exact (Complex.continuous_ofReal.comp
      ((multipole_snd_smooth_homogeneous (p-1) ((isDirectionCone_single.separated U hU).1 a)).1.continuous.comp (continuous_pos j)))
  simp_rw [tagOperator_eq_differential]
  simp only [smul_add]
  apply Integrable.add
  · have h := hη.integrable_mul_smul hM (E.innerTerm_memLp i s l₀ U)
    simpa [Complex.real_smul] using h
  · simp_rw [E.tagDifferential_eq_sum i s p l₀ _ hU,Finset.smul_sum]
    apply integrable_finsetSum
    intro a ha
    exact L2Limit.integrable_smul hη.memLp ((E.space_memLp i s a).const_mul _)

lemma SecondExpansion.sourceFactor_integrable (E : SecondExpansion B W slow)
    (i : A.FullIndex) (s : ℕ) (l₀ : ℝ) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1)))
    {k : ℕ} {S : Config 1 → Config 1 → ℂ} (hS : IsSourceFactor ({0}ᶜ:Set (Config 1)) k S)
    {η : Config 1 → ℝ} (hη : IsTest η) :
    Integrable (fun y=>η y • (S U y*E.innerTerm i s l₀ y U)) :=
  hη.integrable_mul_smul ((IsSplit.of_isSourceFactor hS).fixed_polynomial_bound hU).1
    (E.innerTerm_memLp i s l₀ U)

end PairConeInitial
end MolecularGround
