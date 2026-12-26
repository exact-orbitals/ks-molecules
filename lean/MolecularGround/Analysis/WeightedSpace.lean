module

public import MolecularGround.Analysis.ShiftedInverse
public import MolecularGround.Analysis.SeriesSolution
public import MolecularGround.Statements.OneElectron
public import MolecularGround.Statements.Shared

/-!
# One electron in spaces with an exponential weight

The functions `u` with `e^{t|y|} u ∈ L²` form a copy of `L²`. The equation `(h - L) u = g` of one
electron is tested with smooth functions. In this copy every test function gives one bounded
functional of `u` and one of `g`, so the equation is a closed linear relation.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

variable {t : ℝ} {u v g : R3 → ℂ}

/-- `u` is in `L²` with the weight `e^{t|y|}`. -/
def HasWeight (t : ℝ) (u : R3 → ℂ) : Prop :=
  MemLp (fun y => Real.exp (t * ‖y‖) • u y) 2 volume

/-- The function `e^{t|y|} u` in `L²`. -/
def toWeighted (t : ℝ) (u : R3 → ℂ) : 𝓗 :=
  open Classical in if h : HasWeight t u then MemLp.toLp _ h else 0

/-- The function `u` with `e^{t|y|} u = U`. -/
def ofWeighted (t : ℝ) (U : 𝓗) (y : R3) : ℂ := Real.exp (-(t * ‖y‖)) • U y

theorem coeFn_toWeighted (h : HasWeight t u) :
    toWeighted t u =ᵐ[volume] fun y => Real.exp (t * ‖y‖) • u y := by
  rw [toWeighted, dite_eq_left h]
  exact MemLp.coeFn_toLp h

theorem exp_smul_ofWeighted (U : 𝓗) (y : R3) :
    Real.exp (t * ‖y‖) • ofWeighted t U y = U y := by
  rw [ofWeighted, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem hasWeight_ofWeighted (U : 𝓗) : HasWeight t (ofWeighted t U) := by
  simp only [HasWeight, exp_smul_ofWeighted]
  exact Lp.memLp U

theorem toWeighted_ofWeighted (U : 𝓗) : toWeighted t (ofWeighted t U) = U := by
  refine Lp.ext ((coeFn_toWeighted (hasWeight_ofWeighted U)).trans (ae_of_all _ fun y => ?_))
  exact exp_smul_ofWeighted U y

theorem ofWeighted_toWeighted (h : HasWeight t u) : ofWeighted t (toWeighted t u) =ᵐ[volume] u := by
  filter_upwards [coeFn_toWeighted h] with y hy
  rw [ofWeighted, hy, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem HasWeight.congr (h : HasWeight t u) (huv : u =ᵐ[volume] v) : HasWeight t v :=
  MemLp.ae_eq (huv.mono fun y hy => by simp only [hy]) h

theorem toWeighted_congr (huv : u =ᵐ[volume] v) : toWeighted t u = toWeighted t v := by
  by_cases h : HasWeight t u
  · refine Lp.ext ?_
    filter_upwards [coeFn_toWeighted h, coeFn_toWeighted (h.congr huv), huv] with y h1 h2 h3
    rw [h1, h2, h3]
  · rw [toWeighted, toWeighted, dite_eq_right h, dite_eq_right fun h' => h (h'.congr huv.symm)]

theorem ae_eq_of_toWeighted_eq (hu : HasWeight t u) (hv : HasWeight t v)
    (h : toWeighted t u = toWeighted t v) : u =ᵐ[volume] v :=
  (ofWeighted_toWeighted hu).symm.trans (h ▸ ofWeighted_toWeighted hv)

theorem HasWeight.add (hu : HasWeight t u) (hv : HasWeight t v) :
    HasWeight t fun y => u y + v y := by
  simp only [HasWeight, smul_add]
  exact MemLp.add hu hv

theorem HasWeight.const_smul (hu : HasWeight t u) (c : ℂ) : HasWeight t fun y => c • u y := by
  simp only [HasWeight, smul_comm _ c]
  exact MemLp.const_smul hu c

theorem toWeighted_add (hu : HasWeight t u) (hv : HasWeight t v) :
    toWeighted t (fun y => u y + v y) = toWeighted t u + toWeighted t v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toWeighted (hu.add hv), coeFn_toWeighted hu, coeFn_toWeighted hv,
    Lp.coeFn_add (toWeighted t u) (toWeighted t v)] with y h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, smul_add]

theorem toWeighted_const_smul (hu : HasWeight t u) (c : ℂ) :
    toWeighted t (fun y => c • u y) = c • toWeighted t u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toWeighted (hu.const_smul c), coeFn_toWeighted hu,
    Lp.coeFn_smul c (toWeighted t u)] with y h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_comm]

theorem hasWeight_zero : HasWeight t fun _ => 0 := by
  simp only [HasWeight, smul_zero]
  exact MemLp.zero'

theorem isWeightedH2_zero {t : ℝ} : IsWeightedH2 t (0 : R3 → ℂ) := by
  refine ⟨hasWeight_zero, 0, 0, ⟨⟨MemLp.zero', fun _ => MemLp.zero', fun η _ i => by simp⟩,
    MemLp.zero', fun η _ => by simp⟩, hasWeight_zero⟩

theorem toWeighted_zero : toWeighted t (fun _ => 0) = 0 := by
  simpa using toWeighted_const_smul (hasWeight_zero (t := t)) 0

theorem HasWeight.sum {ι : Type*} (s : Finset ι) {f : ι → R3 → ℂ} (h : ∀ i ∈ s, HasWeight t (f i)) :
    HasWeight t (fun y => ∑ i ∈ s, f i y) ∧
      toWeighted t (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, toWeighted t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using And.intro hasWeight_zero toWeighted_zero
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := h i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi]
    exact ⟨h3.add h1, by rw [toWeighted_add h3 h1, h2]⟩

/-- A smaller weight. -/
theorem HasWeight.mono {t' : ℝ} (hu : HasWeight t u) (ht : t' ≤ t) : HasWeight t' u := by
  have h : MemLp (fun y : R3 => Real.exp ((t' - t) * ‖y‖) • Real.exp (t * ‖y‖) • u y) 2 volume := by
    refine MemLp.mono hu ((by fun_prop : Continuous fun y : R3 =>
      Real.exp ((t' - t) * ‖y‖)).aestronglyMeasurable.smul hu.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (norm_nonneg _)
  refine MemLp.ae_eq (ae_of_all _ fun y => ?_) h
  rw [smul_smul, ← Real.exp_add]
  ring_nf

theorem HasWeight.memLp (hu : HasWeight t u) (ht : 0 ≤ t) : MemLp u 2 volume := by
  have h := hu.mono ht
  simpa [HasWeight] using h

theorem _root_.MolecularGround.IsWeightedH2.mono {t' : ℝ} (hu : IsWeightedH2 t u) (ht : t' ≤ t) :
    IsWeightedH2 t' u :=
  ⟨HasWeight.mono hu.1 ht, hu.2.imp fun _ => Exists.imp fun _ h => ⟨h.1, HasWeight.mono h.2 ht⟩⟩

/-! ### The equation -/

/-- `u` solves `(h - L) u = g` in the weak sense. -/
def IsWeakSolution (mol : Molecule) (L : ℂ) (u g : R3 → ℂ) : Prop :=
  ∀ η : R3 → ℝ, IsTest η → ∫ y, mol.oneElectron η y • u y = ∫ y, η y • (g y + L • u y)

theorem IsWeakSolution.congr {mol : Molecule} {L : ℂ} {u' g' : R3 → ℂ}
    (h : IsWeakSolution mol L u g) (hu : u =ᵐ[volume] u') (hg : g =ᵐ[volume] g') :
    IsWeakSolution mol L u' g' := fun η hη => by
  have h0 : ∫ y, mol.oneElectron η y • u y = ∫ y, mol.oneElectron η y • u' y :=
    integral_congr_ae (hu.mono fun y hy => by simp only [hy])
  rw [← h0, h η hη]
  refine integral_congr_ae ?_
  filter_upwards [hu, hg] with y h1 h2
  rw [h1, h2]

theorem isWeakSolution_iff {mol : Molecule} {L : ℝ} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) : IsWeakSolution mol L u g ↔ ∀ η : R3 → ℝ, IsTest η →
      ∫ y, (mol.oneElectron η y - L * η y) • u y = ∫ y, η y • g y := by
  refine forall₂_congr fun η hη => ?_
  have h0 : MemLp (mol.oneElectron η) 2 volume := by simpa using hη.memLp_oneElectron mol 0
  have h1 := L2Limit.integrable_smul h0 hu
  have h2 := L2Limit.integrable_smul (hη.memLp.const_mul L) hu
  have h3 := L2Limit.integrable_smul hη.memLp hg
  have h4 : ∫ y, (mol.oneElectron η y - L * η y) • u y =
      (∫ y, mol.oneElectron η y • u y) - ∫ y, (L * η y) • u y := by
    rw [← integral_sub h1 h2]
    simp only [sub_smul]
  have h5 : ∫ y, η y • (g y + (L : ℂ) • u y) = (∫ y, η y • g y) + ∫ y, (L * η y) • u y := by
    rw [← integral_add h3 h2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Complex.coe_smul]
    module
  rw [h4, h5, sub_eq_iff_eq_add]

/-- The functional `u ↦ ∫ w u` in the space with the weight. -/
def weightedPairing (t : ℝ) (w : R3 → ℝ) : 𝓗 →L[ℂ] ℂ :=
  open Classical in if h : MemLp (fun y => ((Real.exp (-(t * ‖y‖)) * w y : ℝ) : ℂ)) 2 volume then
    innerSL ℂ (h.toLp _) else 0

theorem weightedPairing_apply (ht : 0 ≤ t) {w : R3 → ℝ} (hw : MemLp w 2 volume) (U : 𝓗) :
    weightedPairing t w U = ∫ y, w y • ofWeighted t U y := by
  have h : MemLp (fun y => ((Real.exp (-(t * ‖y‖)) * w y : ℝ) : ℂ)) 2 volume := by
    refine MemLp.ofReal (MemLp.mono hw ((by fun_prop : Continuous fun y : R3 =>
      Real.exp (-(t * ‖y‖))).aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_))
    change ‖Real.exp (-(t * ‖y‖)) * w y‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by
      have := mul_nonneg ht (norm_nonneg y); linarith))
  rw [weightedPairing, dite_eq_left h, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with y hy
  rw [hy, ofWeighted, RCLike.inner_apply, smul_smul, Complex.conj_ofReal, mul_comm (w y),
    Complex.real_smul, mul_comm]

/-- The functionals of the equation: `h` applied to a test function. -/
def operatorPairing (mol : Molecule) (t : ℝ) (η : {η : R3 → ℝ // IsTest η}) : 𝓗 →L[ℂ] ℂ :=
  weightedPairing t (mol.oneElectron η)

/-- The functionals of the equation: the test functions. -/
def testPairing (t : ℝ) (η : {η : R3 → ℝ // IsTest η}) : 𝓗 →L[ℂ] ℂ := weightedPairing t η

theorem solves_iff (ht : 0 ≤ t) {mol : Molecule} {L : ℂ} {U G : 𝓗} :
    Solves (operatorPairing mol t) (testPairing t) L U G ↔
      IsWeakSolution mol L (ofWeighted t U) (ofWeighted t G) := by
  simp only [Solves, IsWeakSolution, Subtype.forall]
  refine forall₂_congr fun η hη => ?_
  have h0 : MemLp (mol.oneElectron η) 2 volume := by simpa using hη.memLp_oneElectron mol 0
  rw [operatorPairing, testPairing, weightedPairing_apply ht h0, weightedPairing_apply ht hη.memLp]
  refine Eq.congr_right (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_add G (L • U), Lp.coeFn_smul L U] with y h1 h2
  simp only [ofWeighted, h1, Pi.add_apply, h2, Pi.smul_apply, smul_add, smul_comm L]

theorem solves_toWeighted_iff (ht : 0 ≤ t) {mol : Molecule} {L : ℂ} (hu : HasWeight t u)
    (hg : HasWeight t g) : Solves (operatorPairing mol t) (testPairing t) L (toWeighted t u)
      (toWeighted t g) ↔ IsWeakSolution mol L u g := by
  rw [solves_iff ht]
  exact ⟨fun h => h.congr (ofWeighted_toWeighted hu) (ofWeighted_toWeighted hg),
    fun h => h.congr (ofWeighted_toWeighted hu).symm (ofWeighted_toWeighted hg).symm⟩

end MolecularGround
