module
public import MolecularGround.Analysis.PairLowerReindex
public import MolecularGround.Analysis.PairTagConjugation
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The reconstructed inner term is a single physical seriesTerm of the
raw coefficient, not separate derivatives of basis coordinates. -/
lemma SecondExpansion.reconstructedTerm_seriesTerm (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (y : Config 1) :
    E.reconstructedTerm j J l l₀ X y =
      seriesTerm (tagExponent mol 1 slow.rate) ((j:ℤ)-(J:ℤ))
        (fun l₀ U=>E.rawCoeff j J l l₀ X U y) l₀ := by
  funext U
  unfold reconstructedTerm rawCoeff innerTerm seriesTerm
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp [Complex.real_smul]
  ring

/-- The outer physical coefficient uses the same raw coefficient, with
its inner amplitude independent of the differentiated outer variable. -/
lemma SecondExpansion.doubleOuterFunction_seriesTerm (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) :
    E.doubleOuterFunction j J l l₀ X U y = fun Y=>
      E.innerAmplitude j J l₀ U • seriesTerm (tagExponent mol 2 D) (-(j:ℤ))
        (fun l Y=>E.rawCoeff j J l (l₀+Real.log ‖U‖) Y U y) (l-Real.log ‖X‖) Y := by
  funext Y
  unfold doubleOuterFunction rawCoeff termCoordinate seriesTerm
  simp_rw [E.innerTerm_at,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp [Complex.real_smul]
  ring

/-- Joint coefficient smoothness after shifting the inner log by its
radial logarithm. This is a finite polynomial expression. -/
lemma SecondExpansion.rawCoeff_inner_smooth (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (y : Config 1) :
    ContDiffOn ℝ ∞ (fun U=>E.rawCoeff j J l (l₀+Real.log ‖U‖) X U y) ({0}ᶜ:Set (Config 1)) := by
  have hγ := isConeExponent_tagExponent mol 1 slow.rate isDirectionCone_single (by decide)
  unfold rawCoeff LogCoefficient.value
  apply ContDiffOn.sum
  intro a ha
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro b hb
  apply ContDiffOn.sum
  intro p hp
  exact (((contDiffOn_const.add hγ.cone.contDiffOn_log_norm).pow _).smul ((E.regular ⟨j,a⟩ J).smooth b p)).mul contDiffOn_const

lemma SecondExpansion.rawCoeff_outer_smooth (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (j J : ℕ) (l l₀ : ℝ) (U y : Config 1) :
    ContDiffOn ℝ ∞ (fun X=>E.rawCoeff j J (l+Real.log ‖X‖) l₀ X U y) C := by
  have hγ := isConeExponent_tagExponent mol 2 D hC hm
  unfold rawCoeff LogCoefficient.factor
  apply ContDiffOn.sum
  intro a ha
  apply ContDiffOn.mul _ contDiffOn_const
  apply ContDiffOn.sum
  intro p hp
  exact ((contDiffOn_const.add hγ.cone.contDiffOn_log_norm).pow _).smul ((A.regular j).smooth a p)

end PairConeInitial
end MolecularGround

namespace MolecularGround
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian

/-- Normalized higher tag source, in terms of the coefficient b
and its at most second angular derivatives. The amplitude logarithm is
affine in the integer power j and real log l. -/
def normalizedHigherTag {k q : ℕ} (mol : Molecule) (p : ℕ) (y : Fin q → R3)
    (γ : Config k → ℝ) (j : ℤ) (l : ℝ) (b : ℝ → Config k → ℂ) (X : Config k) : ℂ :=
  let g := seriesLogAmplitude γ (j:ℝ) l
  let f := fun Y=>b (l+Real.log ‖Y‖) Y
  mol.tagMultipole (p-1) X y • b l X -
       if p=2 then (1/2:ℝ) • (Δ f X + ∑ a : Fin k×Fin 3,
          ((2*partialDeriv a g X) • partialDeriv a f X+
          (partialDeriv a (partialDeriv a g) X+(partialDeriv a g X)^2) • b l X)) else 0

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

lemma SecondExpansion.innerHigher_normalized (E : SecondExpansion B W slow)
    (j J p : ℕ) (hp : 2 ≤ p) (l₀ l : ℝ) {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) (hU' : U∈({0}ᶜ:Set (Config 1))) (y : Config 1) :
    (E.unitAmplitude l l₀ X U)⁻¹ • (A.amplitude j l X •
      mol.tagOperator slow.rate p (pos y) (E.reconstructedTerm j J l l₀ X y) U) =
        normalizedHigherTag mol p (pos y) (tagExponent mol 1 slow.rate) ((j:ℤ)-(J:ℤ)) l₀
          (fun z V=>E.rawCoeff j J l z X V y) U := by
  rw [E.reconstructedTerm_seriesTerm]
  have he : (E.unitAmplitude l l₀ X U)⁻¹*A.amplitude j l X =
      (Real.exp (-(l₀*tagExponent mol 1 slow.rate U)))⁻¹ := by
    simp only [unitAmplitude,amplitude,hX,Real.log_one,sub_zero,Real.one_rpow,mul_one]
    field_simp
  rw [smul_smul,he]
  exact tagOperator_geTwo_seriesTerm_unit mol slow.rate p hp (pos y)
    (isConeExponent_tagExponent mol 1 slow.rate isDirectionCone_single (by decide)) _ _ _ hU' hU
    (E.rawCoeff_inner_smooth j J l l₀ X y)

lemma SecondExpansion.outerHigher_normalized (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (j J p : ℕ) (hp : 2 ≤ p)
    (l₀ l : ℝ) {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) (hX' : X∈ C) (y : Config 1) :
    (E.unitAmplitude l l₀ X U)⁻¹ •
      mol.tagOperator D p (pos y) (E.doubleOuterFunction j J l l₀ X U y) X =
        normalizedHigherTag mol p (pos y) (tagExponent mol 2 D) (-(j:ℤ)) l
          (fun z Y=>E.rawCoeff j J z l₀ Y U y) X := by
  rw [E.doubleOuterFunction_seriesTerm]
  simp only [hX,hU,Real.log_one,add_zero,sub_zero]
  let f := seriesTerm (tagExponent mol 2 D) (-(j:ℤ)) (fun z Y=>E.rawCoeff j J z l₀ Y U y) l
  have hγ := isConeExponent_tagExponent mol 2 D hC hm
  have hf : ContDiffOn ℝ ∞ f C := by
    have he : Set.EqOn f (fun Y=>Real.exp (seriesLogAmplitude (tagExponent mol 2 D) (-(j:ℤ):ℝ) l Y) •
      E.rawCoeff j J (l+Real.log ‖Y‖) l₀ Y U y) C := by
      intro Y hY
      dsimp only

      rw [seriesLogAmplitude_exp _ _ (hγ.cone.ne_zero Y hY)]
      simp [f,seriesTerm]
    exact ((seriesLogAmplitude_smooth hγ _ _).exp.smul (E.rawCoeff_outer_smooth hC hm j J l l₀ U y)).congr he
  rw [tagOperator_geTwo_const_smul mol D p hp (pos y) _ f hC.isOpen hX' hf]
  have he : (E.unitAmplitude l l₀ X U)⁻¹*E.innerAmplitude j J l₀ U =
      (Real.exp (-(l*tagExponent mol 2 D X)))⁻¹ := by
    simp only [unitAmplitude,innerAmplitude,hU,Real.one_rpow,mul_one]
    field_simp
  rw [smul_smul,he]
  exact tagOperator_geTwo_seriesTerm_unit mol D p hp (pos y) hγ _ _ _ hX' hX
    (E.rawCoeff_outer_smooth hC hm j J l l₀ U y)

/-- Fixed-order shifted forcing, with every summand expressed as
an explicit normalized tag source of a strictly earlier second order.
No additional spectral, analytic, or growth hypothesis is needed. -/
theorem SecondExpansion.shiftedLower_normalized (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (i n : ℕ) (l₀ l : ℝ)
    {X : Config m} {U : Config 1} (hX : ‖X‖=1) (hU : ‖U‖=1)
    (hX' : X∈ C) (hU' : U∈({0}ᶜ:Set (Config 1))) :
    ∀ᵐ y : Config 1, E.shiftedLower i n l₀ l X U y =
      (∑ k∈Finset.range i,
        normalizedHigherTag mol (i+1-k) (pos y) (tagExponent mol 1 slow.rate) ((n:ℤ)-(k:ℤ)) l₀
          (fun z V=>E.doubleCoeff k n z l X V y) U) +
      (∑ a∈Finset.range i, if a+2 ≤ n then
        normalizedHigherTag mol (a+2) (pos y) (tagExponent mol 2 D) (-((slow.index+n-(a+2):ℕ):ℤ)) l
          (fun z Y=>E.doubleCoeff (i-1-a) (n-(a+2)) l₀ z Y U y) X else 0) := by
  filter_upwards [E.shiftedLower_reindex i n l₀ l X hU'] with y hy
  rw [hy,smul_add,Finset.smul_sum,Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [E.innerHigher_normalized _ _ _ (by omega) l₀ l hX hU hU' y]
    rw [show ((slow.index+n:ℕ):ℤ)-((slow.index+k:ℕ):ℤ)=(n:ℤ)-(k:ℤ) by push_cast; ring]
    rfl
  · apply Finset.sum_congr rfl
    intro a ha
    by_cases h : a+2 ≤ n
    · simp only [if_pos h]
      rw [E.outerHigher_normalized hC hm _ _ _ (by omega) l₀ l hX hU hX' y]
      rw [show slow.index+i+1-(a+2)=slow.index+(i-1-a) by have := Finset.mem_range.1 ha; omega,
        show slow.index+n-(a+2)=slow.index+(n-(a+2)) by omega]
      rfl
    · simp [h]

end PairConeInitial
end MolecularGround
