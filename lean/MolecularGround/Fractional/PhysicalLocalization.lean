module

public import MolecularGround.Fractional.ComplexCutoffFormIdentity
public import MolecularGround.Fractional.ComplexKineticCutoffLower
public import MolecularGround.Fractional.RealFormCutoffLower

/-!
# Common-density localization on the physical comparison matrices
-/

open Filter

public section

namespace MolecularGround.Fractional

/-- Localizing both matrices in the same representing potential recovers the
comparison bounds without requiring an uncut kinetic witness for the competitor. -/
theorem commonDensityLocalization : CommonDensityLocalization := by
  intro N T E ρ w X Y hc hw hX hY hE
  have hwR := (inClosableClass_complex_iff_real w).mp hw
  obtain ⟨θ, B, hθ, hballs, hB⟩ := exists_cosCutoff
  have h0 (x : R3) : ∀ᶠ k in atTop, θ k x = 0 :=
    (hballs ‖x‖).mono fun k hk => hk x le_rfl
  let χ (k : ℕ) (x : R3) := Real.cos (θ k x)
  refine ⟨χ, ⟨?_, Y.le_liminf_localizedKineticTrace h0,
    X.le_liminf_localizedFormTrace hwR (fun k => (hθ k).isTest) h0,
    X.limsup_localizedKineticTrace_le hX.2.1 hθ hB, ?_,
    DensityMatrix.kineticTrace_ne_bot, real_formTrace_ne_bot hwR⟩⟩
  · intro k
    have hx := X.real_cutoff_form_identity hX.2.1 hX.1 hc hwR (hθ k)
    obtain ⟨U, hu, hy, _⟩ := Y.exists_complex_cut_traceValues hY hc hwR hE (hθ k)
    simp only [χ]
    rw [hx, hu, hy, EReal.coe_add]
    ac_rfl
  · exact Y.limsup_localizedComplexFormTrace_le hY hc hwR hE hθ h0 hB

theorem commonFormComparison : CommonFormComparison :=
  commonFormComparison_of_localization commonDensityLocalization groundTransfer

end MolecularGround.Fractional
