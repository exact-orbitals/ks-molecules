module

public import MolecularGround.Proofs.RealParts

/-!
# Real matrices suffice

For a real potential the class `𝒞₂` and the represented densities are the same with real and with
complex orbitals. A density matrix with real orbitals is one with complex orbitals, with the same
density and the same energies. In the other direction the real part of a density matrix has the same
density and the same energy (`DensityMatrix.exists_real`).
-/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

namespace DensityMatrix

variable {N : ℕ} (γ : DensityMatrix ℝ N)

/-- A density matrix with real orbitals as one with complex orbitals. -/
def toComplex : DensityMatrix ℂ N where
  orbital i x := (γ.orbital i x : ℂ)
  occupation := γ.occupation
  memLp i hi := Complex.ofRealCLM.comp_memLp' (γ.memLp i hi)
  orthonormal i j hi hj := by
    have h1 : ∀ x, inner ℂ (γ.orbital i x : ℂ) (γ.orbital j x : ℂ) =
        ((⟪γ.orbital i x, γ.orbital j x⟫_ℝ : ℝ) : ℂ) := fun x => by
      simp only [RCLike.inner_apply, Complex.conj_ofReal, conj_trivial, Complex.ofReal_mul]
    simp only [h1]
    rw [integral_complex_ofReal, γ.orthonormal i j hi hj]
    split_ifs <;> simp
  occupation_nonneg := γ.occupation_nonneg
  occupation_le_two := γ.occupation_le_two
  trace := γ.trace

variable {γ}

lemma HasDensity.toComplex {ρ : R3 → ℝ} (h : γ.HasDensity ρ) : γ.toComplex.HasDensity ρ := by
  filter_upwards [h] with x hx
  exact hx.congr_fun fun i => by simp only [DensityMatrix.toComplex, Complex.norm_real]

lemma HasEnergy.toComplex {v : R3 → ℝ} {E : ℝ} (h : γ.HasEnergy v E) :
    γ.toComplex.HasEnergy v E := by
  obtain ⟨e, he, hs⟩ := h
  exact ⟨e, fun i hi => (he i hi).ofReal (γ.memLp i hi), hs⟩

lemma HasKineticEnergy.toComplex {T : ℝ} (h : γ.HasKineticEnergy T) :
    γ.toComplex.HasKineticEnergy T := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨fun i c x => (g i c x : ℂ), fun i hi => (hg i hi).clm Complex.ofRealCLM,
    hs.congr_fun fun i => by simp only [DensityMatrix.toComplex, Complex.norm_real]⟩

end DensityMatrix

theorem realMatricesSuffice : RealMatricesSuffice := by
  refine fun v => ⟨inClosableClass_complex_iff_real v, fun hv N ρ => ⟨?_, ?_⟩⟩
  · rintro ⟨γ, ⟨E, hE, hmin⟩, hρ, hT⟩
    obtain ⟨γ', hE', hρ', hT'⟩ := γ.exists_real hv hE
    exact ⟨γ', ⟨E, hE', fun γ'' E' h => hmin _ E' (h.toComplex)⟩, hρ' ρ hρ, hT' hT⟩
  · rintro ⟨γ, ⟨E, hE, hmin⟩, hρ, T, hT⟩
    refine ⟨γ.toComplex, ⟨E, hE.toComplex, fun γ' E' h => ?_⟩, hρ.toComplex, T, hT.toComplex⟩
    obtain ⟨γ'', h', -⟩ := γ'.exists_real hv h
    exact hmin γ'' E' h'

end MolecularGround
