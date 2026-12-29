module

public import MolecularGround.Fractional.NormalFockRepresentationFromClosure
public import MolecularGround.Fractional.SectorFiniteSliceRepresentation

/-!
# A stationary normal Fock representation

The scalar eigenvalue in the closed-sector polarization is the sum of
the occupied shifted orbital eigenvalues. The vacuum has eigenvalue zero.
The determinant law, natural occupations and competing waves are kept fixed.
-/

open MeasureTheory
open scoped ContDiff ENNReal

@[expose] public section

namespace MolecularGround.Fractional

theorem SlaterStationary.IsStationary.sectorFormEigenvector
    {n : ℕ} {v : R3 → ℝ} {s E : ℝ} {ψ : Spins n → Config n → ℂ}
    (h : SlaterStationary.IsStationary v ψ E)
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v s)
    (hm : ∀ σ, MemLp (ψ σ) 2 volume)
    (hψ : HasClosedNoninteractingSectorValue v s ψ (E + n * s))
    (laws : SectorRecovery.ClosureLaws v s) :
    IsSectorFormEigenvector v s ψ (E + n * s) := by
  refine ⟨hψ, fun t ht => ?_⟩
  cases n with
  | zero =>
    exact ⟨0,0,vacuum_hasClosedNoninteractingSectorValue _ _ _,
      vacuum_hasClosedNoninteractingSectorValue _ _ _,
      by rw [hasClosedNoninteractingSectorValue_vacuum hψ]; simp⟩
  | succ n => exact h.closed_test_of_closure hv hs hm hψ ht laws

theorem PhysicalRepresentation.normal_stationary_of_closure
    {mol : Molecule} {N : ℝ} {ρ : R3 → ℝ} (h : PhysicalRepresentation mol N ρ)
    (laws : ∀ (w : R3 → ℝ) (s : ℝ), InClosableClass ℂ w → ValidFormShift ℂ w s →
      SectorRecovery.ClosureLaws w (s+1)) :
    NormalFockStationaryTarget mol N ρ := by
  obtain ⟨r,v,Y,L,ε,E,hae,hc,hp,hv,hg,hd,hE,hm,hb,hsmooth,hmean,hρ,he,ha,hmin,hT,hu⟩ :=
    h.normal_realization_of_closure laws
  refine ⟨r,v,Y,L,ε,E,hae,hc,hp,hv,hg,hd,hE,hm,hb,hsmooth,hmean,hρ,he,?_,hmin,hT,hu⟩
  intro k hk
  obtain ⟨hn,hstat,hval⟩ := ha k hk
  refine ⟨hn,hstat,fun s hs => ?_⟩
  have hsum : (∑ b ∈ L.S k, (ε b.1 + s)) =
      (∑ b ∈ L.S k, ε b.1) + (L.S k).card * s := by simp [Finset.sum_add_distrib]
  rw [hsum]
  exact hstat.sectorFormEigenvector hv hs ((L.ensemble.vector k).memLp _)
    (hsum ▸ hval s) ((laws v s hv hs).of_add_one hv hs)

end MolecularGround.Fractional
