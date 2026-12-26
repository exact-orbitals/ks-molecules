module

public import MolecularGround.ConeExpansions
public import MolecularGround.Analysis.ConeGeometry

/-!
# No faster decay in all components

In a cone of directions of escape not all spin components decay faster than the exponential rate.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
@[expose] public noncomputable section
namespace MolecularGround

variable {n m q : ℕ}

/-- Not all components decay faster over every compact set of directions: finitely many gains over
one closed cap of directions would have a common one, and this is excluded by `IsEscape.no_gain`. -/
lemma IsEscape.not_all_faster {Ψ : Spins n → Config n → ℂ} {e : Division n m q}
    {D : ℝ} {C : Set (Config m)} (he : IsEscape Ψ e D C) :
    ¬ ∀ σ, HasFasterDecay e D C (Ψ σ) := by
  intro hfast
  obtain ⟨ν,hν,κ,hκ,hκ2,hcap⟩ := exists_direction he.cone he.leaving_pos
  have hK : unitCap ν κ ⊆ C := by
    intro X hX
    have hne : X ≠ 0 := fun hz => by simp [hz,unitCap] at hX
    exact hcap X hne (by rw [hX.1,mul_one]; exact hX.2)
  have hround : roundCone ν κ ⊆ C := by
    intro X hX
    have hne : X ≠ 0 := fun hz => by simp [hz,roundCone] at hX
    exact hcap X hne hX.le
  have hcompact := isCompact_unitCap ν κ
  choose c hc hmem using fun σ => hfast σ (unitCap ν κ) hK hcompact
  let ε := (1+∑ σ, (c σ)⁻¹)⁻¹
  have hsum : 0 ≤ ∑ σ, (c σ)⁻¹ := Finset.sum_nonneg fun σ _ => inv_nonneg.2 (hc σ).le
  have hε : 0 < ε := inv_pos.2 (by linarith)
  have hεc (σ : Spins n) : ε ≤ c σ := by
    have hh : (c σ)⁻¹ ≤ ∑ τ, (c τ)⁻¹ := Finset.single_le_sum
      (f:=fun τ : Spins n => (c τ)⁻¹) (fun τ _ => inv_nonneg.2 (hc τ).le) (Finset.mem_univ σ)
    have hz : 0 < 1+∑ τ, (c τ)⁻¹ := by linarith
    dsimp [ε]
    rw [inv_le_iff_one_le_mul₀ hz]
    have hcx := hc σ
    have heq : c σ*(c σ)⁻¹ = 1 := mul_inv_cancel₀ hcx.ne'
    nlinarith [mul_le_mul_of_nonneg_left hh hcx.le]
  obtain ⟨σ,hσ⟩ := he.no_gain (roundCone ν κ) hround
    (isDirectionCone_roundCone he.cone hν hκ hround) 1 one_pos ε hε
  apply hσ
  have hsubset : {x : Config n | e.leaving x ∈ roundCone ν κ ∧ ‖e.staying x‖ < 1*‖e.leaving x‖} ⊆
      {x | e.leaving x ∈ coneOver (unitCap ν κ)} := by
    intro x hx
    have hne : e.leaving x ≠ 0 := fun hz => by
      have hh := hx.1
      simp [roundCone,hz] at hh
    exact mem_coneOver_unitCap hne hx.1.le
  have hm := (hmem σ).mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hψ : MemLp (Ψ σ) 2 volume := by simpa using he.rate_below 0 he.rate_pos σ
  have hcont : Continuous (fun x : Config n => Real.exp ((D+ε)*‖e.leaving x‖)) :=
    Real.continuous_exp.comp (continuous_const.mul e.continuous_leaving.norm)
  apply hm.norm.mono' (hcont.aestronglyMeasurable.smul (hψ.restrict _).aestronglyMeasurable)
  filter_upwards with x
  change ‖Real.exp ((D+ε)*‖e.leaving x‖) • Ψ σ x‖ ≤ _
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_right (hεc σ) (norm_nonneg (e.leaving x)),
    mul_nonneg (hc σ).le (norm_nonneg (e.staying x))]

end MolecularGround
