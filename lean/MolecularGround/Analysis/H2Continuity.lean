module

public import MolecularGround.Analysis.HighOrderFourierBound
public import MolecularGround.Analysis.SecondOrder

/-!
# Functions in `H²(ℝ³)` are continuous

A function in `H²(ℝ³)` has a continuous representative, and its values are bounded by the norms in
`L²` of the function and of its Laplacian.
-/

open MeasureTheory

@[expose] public noncomputable section

namespace MolecularGround

/-- A function in `H²(ℝ³)` has a continuous representative that is bounded by its norm. -/
theorem exists_continuous_representative_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ {f l : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ}, HasH2Laplacian f g l → ∃ u : R3 → ℂ, Continuous u ∧ u =ᵐ[volume] f ∧
      ∀ x, ‖u x‖ ≤ K * ((eLpNorm f 2 volume).toReal + (eLpNorm l 2 volume).toReal) := by
  obtain ⟨K, hK, h⟩ := exists_uniform_limit (ι := Fin 3) 1 (by norm_num)
  refine ⟨K, hK, fun {f l g} hf => ?_⟩
  obtain ⟨v, H, hv, hl⟩ := hf.exists_testLimit
  obtain ⟨u, hu, huf, -, hb⟩ := h hv.isTest hv.limit hv.laplacian
  exact ⟨u, hu, huf, fun x => by simpa only [eLpNorm_congr_ae hl] using hb x⟩

lemma HasH2Laplacian.exists_continuous_representative {f l : R3 → ℂ} {g : Fin 3 → R3 → ℂ}
    (h : HasH2Laplacian f g l) : ∃ u : R3 → ℂ, Continuous u ∧ u =ᵐ[volume] f := by
  obtain ⟨K, -, hK⟩ := exists_continuous_representative_bound
  obtain ⟨u, hu, huf, -⟩ := hK h
  exact ⟨u, hu, huf⟩

end MolecularGround
