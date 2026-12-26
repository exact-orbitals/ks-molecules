module

public import MolecularGround.Analysis.ContinuumFiniteSheets
public import MolecularGround.Analysis.ContinuumPhysicalMatrixSymmetry
public import MolecularGround.Analysis.ContinuumPositiveContinuation
public import MolecularGround.Analysis.ContinuumSheets
public import MolecularGround.Analysis.ContinuumSmallSheet

/-!
# Functions that do not show at any level

This file proves `Continuum`. Let `Φ E = ∑ᵢ ⟨gᵢ, (h - E)⁻¹ fᵢ⟩`. The sum has no mass at the levels,
so `Φ` is the Stieltjes transform of a finite complex measure on `[0, ∞)`. The bilinear pairing is
symmetric, so each term is an integral of `fᵢ` with the solution for a source of compact support.
Hence `Φ` has a sheet and continues across the positive axis (`Molecule.exists_sheets`), and the
same holds with `g` and `f` exchanged. Then the measure is zero
(`sum_integral_inner_eq_zero_of_sheets`).
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace Real

public section

namespace MolecularGround

/-- A finite sum of pairings `∫ fᵢ (h - E)⁻¹ gᵢ` has a sheet and continues across the positive axis,
if the `gᵢ` have compact support and the `fᵢ` have an exponential weight. -/
theorem Molecule.exists_sheets (mol : Molecule) (hLC : LocalCompactness) (hn : 0 < mol.numNuclei)
    (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ) (hCpot : 0 ≤ Cpot)
    (hW : ∀ v, W v =ᵐ[volume] fun x => mol.potential x • continuumPhysicalH1Jet none v x)
    (hWkin : ∀ v, ‖W v‖ ^ 2 ≤ Cpot * ∑ i : Fin 3, ‖continuumPhysicalH1Jet (some i) v‖ ^ 2)
    {R : ℝ} (hR : 1 ≤ R) (hN : ∀ i, Real.exp (1 / 4) * (4 * ‖mol.position i‖ + 1) ≤ R)
    {κ : ℝ} (hκ : 0 < κ) (M : ℕ) :
    ∃ δ β : ℝ, 0 < δ ∧ δ < π / 2 ∧ π / 2 < β ∧ ∀ (g f : Fin M → ContinuumL2) (Φ : ℂ → ℂ),
      (∀ i, ∀ᵐ x : R3, R ≤ ‖x‖ → g i x = 0) →
      (∀ i, MemLp (fun x : R3 => Real.exp (κ * ‖x‖) • f i x) 2 volume) →
      (∀ E : ℂ, 0 < E.im → ∑ i, continuumMatrixResolvent
        (continuumRealCoulombForm continuumPhysicalH1Jet W E) (g i) (f i) = Φ E) →
      ContinuesAcross Φ ∧ ∃ x₀ C c : ℝ, 0 < c ∧ ∃ A, IsSheet Φ A δ β x₀ C c := by
  obtain ⟨N, hN0, hNd⟩ := smoothTransition_deriv_bound
  have hη : 0 < min (π / 1000) (1 / (16 * (N + 1))) := by positivity
  have hη' := min_le_left (π / 1000) (1 / (16 * (N + 1)))
  refine ⟨24 * min (π / 1000) (1 / (16 * (N + 1))), π - 12 * min (π / 1000) (1 / (16 * (N + 1))),
    by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
    fun g f Φ hg hf hΦ => ⟨?_, ?_⟩⟩
  · exact (ContinuesAcross.sum Finset.univ fun i _ hb => mol.exists_continuation_resolvent hLC hn W
      Cpot hCpot hW hWkin (one_pos.trans_le hR) hN (g i) (f i)
      ((hg i).mono fun x hx h => hx h.le) hκ (hf i) hb).congr hΦ
  · obtain ⟨x₀, C, c, -, hc, A, hA⟩ := exists_isSheet_sum Finset.univ _ _ _ fun i => by
      obtain ⟨-, -, -, x₀, C, c, -, hC, hc, h⟩ := mol.continuumSmallSheet hLC hn W Cpot hCpot hW
        hWkin N hN0 hNd R hR hN (g i) (f i) (hg i) κ hκ (hf i)
      exact ⟨x₀, C, c, hC, hc, h⟩
    exact ⟨x₀, C, c, hc, A, hA.congr (by positivity) (by linarith [Real.pi_pos]) (by linarith) hΦ⟩

/-- **The continuum.** -/
theorem continuum (hLC : LocalCompactness) (hReduced : ReducedInverse) (hLev : OneElectronLevels) :
    Continuum := by
  intro mol hn M g f κ hg hgC hκ hfW hzero
  have hf i := continuum_memLp_of_weight (fun x : R3 => ‖x‖) measurable_norm norm_nonneg (f i) κ
    hκ.le (hfW i)
  let G i := (hg i).toLp (g i)
  let F i := (hf i).toLp (f i)
  -- one radius for the nuclei and all `gᵢ`
  choose r _ hr using fun i => (hgC i).exists_pos_le_norm
  obtain ⟨R, hR, hN, hRr⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_all.2 fun a => eventually_ge_atTop
      (Real.exp (1 / 4) * (4 * ‖mol.position a‖ + 1))).and
        (eventually_all.2 fun i => eventually_ge_atTop (r i)))).exists
  have hG i : ∀ᵐ x : R3, R ≤ ‖x‖ → G i x = 0 := by
    filter_upwards [(hg i).coeFn_toLp] with x hx h
    exact hx.trans (hr i x ((hRr i).trans h))
  have hF i : MemLp (fun x : R3 => Real.exp (κ * ‖x‖) • F i x) 2 volume := by
    refine (memLp_congr_ae ?_).1 (hfW i)
    filter_upwards [(hf i).coeFn_toLp] with x hx
    rw [hx]
  -- the operator and the pairings
  obtain ⟨W, Cpot, hCpot, hW, hWkin⟩ := continuumPhysicalH1Potential mol
  obtain ⟨c₀, hc₀, hB⟩ := exists_isShiftedInverse mol
  obtain ⟨c, hcc, hc⟩ : ∃ c, c₀ ≤ c ∧ 1 + 2 * ‖W‖ ^ 2 ≤ c := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨B, hB⟩ := hB c hcc
  have hneg := continuum_negative_sum_eq_zero hReduced hLev mol c B hB g f hg hf hzero
  have hinj := continuumShiftedInverse_injective mol c B hB.eq_iff
  have hΦ (E : ℂ) (hE : 0 < E.im) : ∑ i, continuumMatrixResolvent
      (continuumRealCoulombForm continuumPhysicalH1Jet W E) (continuumLpConj (G i)) (F i) =
      continuumAggregateStieltjes B hB.isPositive.isSelfAdjoint c G F E := by
    rw [continuumAggregateStieltjes_eq_resolvent B _ hinj c G F hneg.1 hneg.2 E hE.ne']
    exact Finset.sum_congr rfl fun i _ => (continuumPhysicalMatrix_symm mol W hW hE.ne' _ _).trans
      (continuumPhysicalMatrix_conj mol W hW hc hB hE.ne' _ _)
  have hΨ (E : ℂ) (hE : 0 < E.im) : ∑ i, continuumMatrixResolvent
      (continuumRealCoulombForm continuumPhysicalH1Jet W E) (G i) (continuumLpConj (F i)) =
      continuumAggregateStieltjes B hB.isPositive.isSelfAdjoint c F G E := by
    have h2 i : F i + G i = G i + F i := add_comm _ _
    rw [continuumAggregateStieltjes_eq_resolvent B _ hinj c F G
      (by simpa only [h2, continuumEnergyMeasure_sub_comm _ _ _ (F _)] using hneg.1)
      (by simpa only [continuumEnergyMeasure_add_I_smul] using hneg.2.symm) E hE.ne']
    exact Finset.sum_congr rfl fun i _ => continuumPhysicalMatrix_conj mol W hW hc hB hE.ne' _ _
  -- the sheets
  obtain ⟨δ, β, hδ, hδ', hβ, h⟩ := mol.exists_sheets hLC hn W Cpot hCpot hW hWkin hR hN hκ M
  obtain ⟨hΦ', x₁, C₁, c₁, hc₁, A₁, h₁⟩ := h _ _ _ (fun i => continuumLpConj_compact (hG i)) hF hΦ
  obtain ⟨hΨ', x₂, C₂, c₂, hc₂, A₂, h₂⟩ := h _ _ _ hG (fun i => continuumLpConj_weighted (hF i)) hΨ
  exact sum_integral_inner_eq_zero_of_sheets hReduced hLev mol hn (hc₀.trans_le hcc).ne' B hB g f hg hf
    hzero hδ hδ' hβ hβ hc₁ hc₂ h₁ h₂ hΦ' hΨ'

end MolecularGround
