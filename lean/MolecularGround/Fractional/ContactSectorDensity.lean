module

public import MolecularGround.Analysis.OnePoint
public import MolecularGround.Analysis.FormChange
public import MolecularGround.Joins.Density
public import MolecularGround.Proofs.DensityRegular

/-!
# Density of one occupied contact sector

This construction starts with a normalized countable family of sector ground
states and its probability weights. No Fock ground-support claim is used.
-/

open MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {mol : Molecule} {n : ℕ}

/-- The spin-summed one-body density of a nonvacuum sector vector. -/
def contactSectorVectorDensity (s : State mol (n + 1)) : R3 → ℝ :=
  onePoint fun _ x => s.totalDensity x

theorem contactSectorVectorDensity_nonneg (s : State mol (n + 1)) (x : R3) :
    0 ≤ contactSectorVectorDensity s x := by
  unfold contactSectorVectorDensity onePoint
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => s.totalDensity_nonneg _

theorem contactSectorVectorDensity_integrable (s : State mol (n + 1)) :
    Integrable (contactSectorVectorDensity s) :=
  integrable_onePoint fun _ => s.integrable_totalDensity

/-- The set integral of the sector vector density is its expected number in the region. -/
theorem setIntegral_contactSectorVectorDensity (s : State mol (n + 1))
    {A : Set R3} (hA : MeasurableSet A) :
    ∫ y in A, contactSectorVectorDensity s y = s.electronsIn A := by
  let χ := A.indicator (fun _ => (1 : ℝ))
  have hm : Measurable χ := measurable_const.indicator hA
  have hχ (x : R3) : |χ x| ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [χ, hx]
  have hI (j : Fin (n + 1)) : Integrable fun x => χ (pos x j) * s.totalDensity x :=
    integrable_pos_mul hm hχ s.integrable_totalDensity
  have hχf : A.indicator (contactSectorVectorDensity s) =
      fun x => χ x * contactSectorVectorDensity s x := by
    funext x
    by_cases hx : x ∈ A <;> simp [χ, hx]
  rw [← integral_indicator hA, hχf]
  change (∫ y, χ y * onePoint (fun _ x => s.totalDensity x) y) = _
  rw [(integral_mul_onePoint hI).2]
  calc
    _ = ∑ j, ∑ σ, ∫ x, χ (pos x j) * ‖s.ψ σ x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [State.totalDensity, Finset.mul_sum]
      exact integral_finsetSum _ fun σ _ => s.integrable_electronsIn hA σ j
    _ = s.electronsIn A := by
      rw [Finset.sum_comm, State.electronsIn]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp_rw [Finset.sum_mul]
      exact (integral_finsetSum _ fun j _ => s.integrable_electronsIn hA σ j).symm

theorem integral_contactSectorVectorDensity (s : State mol (n + 1)) (hs : s.IsNormalized) :
    (∫ x, contactSectorVectorDensity s x) = (n + 1 : ℝ) := by
  rw [← setIntegral_univ, setIntegral_contactSectorVectorDensity s MeasurableSet.univ]
  simp only [State.electronsIn, Set.indicator_univ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, integral_const_mul, ← Finset.mul_sum]
  rw [show (∑ σ, ∫ x, ‖s.ψ σ x‖ ^ 2) = 1 from hs, mul_one, Nat.cast_add, Nat.cast_one]

/-- A normalized countable mixture has an integrable sector density with the
exact set-integral formula for the supplied probabilities and states. -/
theorem exists_contactSectorDensity (s : ℕ → State mol (n + 1)) (p : ℕ → ℝ)
    (hs : ∀ k, (s k).IsNormalized) (hp : ∀ k, 0 ≤ p k) (hP : HasSum p 1) :
    ∃ ρ : R3 → ℝ, Integrable ρ ∧ (∀ᵐ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = (n + 1 : ℝ) ∧
      ∀ A, MeasurableSet A → HasSum (fun k => p k * (s k).electronsIn A) (∫ x in A, ρ x) := by
  let f := fun k x => p k * contactSectorVectorDensity (s k) x
  have hi (k : ℕ) : Integrable (f k) := (contactSectorVectorDensity_integrable (s k)).const_mul _
  have hf (k : ℕ) (x : R3) : 0 ≤ f k x :=
    mul_nonneg (hp k) (contactSectorVectorDensity_nonneg (s k) x)
  have hnorm (k : ℕ) : (∫ x, ‖f k x‖) = p k * (n + 1 : ℝ) := by
    simp only [Real.norm_of_nonneg (hf k _)]
    exact (integral_const_mul _ _).trans (congrArg (p k * ·)
      (integral_contactSectorVectorDensity (s k) (hs k)))
  obtain ⟨ρ, hρ, hsum, hsets⟩ := exists_integrable_hasSum hi
    (by simpa only [hnorm] using (hP.mul_right (n + 1 : ℝ)).summable)
  refine ⟨ρ, hρ, hsum.mono fun x hx => hx.nonneg fun k => hf k x, ?_, fun A hA => ?_⟩
  · have h := hsets Set.univ
    simp only [setIntegral_univ, f, integral_const_mul, integral_contactSectorVectorDensity _ (hs _)] at h
    simpa only [one_mul] using h.unique (hP.mul_right (n + 1 : ℝ))
  · refine (hsets A).congr_fun fun k => ?_
    rw [show (∫ x in A, f k x) = p k * (∫ x in A, contactSectorVectorDensity (s k) x) from
      integral_const_mul _ _, setIntegral_contactSectorVectorDensity _ hA]

/-- The integer provider's positive regular representative, with the exact
region identity for the original sector family. The inputs to the provider's
positivity argument are kept explicit. -/
theorem exists_positiveRegularContactSectorDensity
    (binding : Binding) (small : NoZeroInSmallCases) (descent : Descent)
    (formal : ZeroGivesFormalSolution) (none : NoFormalSolution)
    (hbind : groundEnergy mol (n + 1) < groundEnergy mol n)
    (s : ℕ → State mol (n + 1)) (p : ℕ → ℝ) (hs : ∀ k, (s k).IsGround)
    (hp : ∀ k, 0 ≤ p k) (hP : HasSum p 1) :
    ∃ ρ : R3 → ℝ, IsRegularDensity mol (n + 1) ρ ∧ (∀ x, 0 < ρ x) ∧
      ∀ A, MeasurableSet A → HasSum (fun k => p k * (s k).electronsIn A) (∫ x in A, ρ x) := by
  obtain ⟨ρ, hρ, _, _, hA⟩ := exists_contactSectorDensity s p (fun k => (hs k).1) hp hP
  have hG : IsGroundDensity mol (n + 1) ρ := ⟨p, s, hp, hP, hs, hρ, hA⟩
  obtain ⟨ρ', hae, hreg, hpos⟩ := exists_positive_representative binding groundDensityRegular
    small descent formal none hbind hG
  refine ⟨ρ', hreg, hpos, fun A hAm => ?_⟩
  rw [setIntegral_congr_ae hAm (hae.mono fun _ hx _ => hx)]
  exact hA A hAm

end MolecularGround.Fractional
