module

public import MolecularGround.Analysis.ContinuumPotentialMultiplier

/-! Construct the physical Coulomb potential multiplier directly in the
concrete Sobolev jet space, retaining the kinetic-only Hardy estimate. -/

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumPotentialMultiplier_kinetic_generic {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (mol : Molecule) (J : ContinuumJetIndex → V →L[ℂ] ContinuumL2)
    (hG : ∀ u, HasH1Gradient (J none u) (fun i => J (some i) u))
    (hNorm : ∀ u, ‖u‖^2=‖J none u‖^2+∑ i : Fin 3, ‖J (some i) u‖^2) :
    ∃ (W : V →L[ℂ] ContinuumL2) (C : ℝ), 0≤C ∧
      (∀ u, W u=ᵐ[volume] (fun x => mol.potential x • J none u x)) ∧
      (∀ u, ‖W u‖^2≤C*∑ i : Fin 3, ‖J (some i) u‖^2) := by
  obtain ⟨C,hC,hV⟩ := exists_potential_bound mol
  have h (u : V) := hV ℂ _ _ (hG u)
  let W : V →ₗ[ℂ] ContinuumL2 :=
    { toFun := fun u => (h u).1.toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add (J none u) (J none v)] with x hx
        rw [map_add,hx]
        simp [smul_add]
      map_smul' := fun c u => by
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c (J none u)] with x hx
        rw [map_smul,hx]
        simp [smul_comm]
        ring }
  have hnorm (u : V) : ‖W u‖^2≤C*∑ i : Fin 3,‖J (some i) u‖^2 := by
    change ‖(h u).1.toLp _‖^2≤_
    rw [Lp.norm_toLp,toReal_eLpNorm_sq (h u).1]
    have hh (i : Fin 3) : (∫ x,‖J (some i) u x‖^2)=‖J (some i) u‖^2 := by
      rw [Lp.norm_def,toReal_eLpNorm_sq (Lp.memLp _)]
    have hp := (h u).2
    simp_rw [hh] at hp
    exact hp
  have hbound (u : V) : ‖W u‖≤Real.sqrt C*‖u‖ := by
    have hs := hnorm u
    have hn := hNorm u
    have hh : C*(∑ i : Fin 3,‖J (some i) u‖^2)≤C*‖u‖^2 :=
      mul_le_mul_of_nonneg_left (by rw [hn]; linarith [sq_nonneg ‖J none u‖]) hC
    have h1 := hs.trans hh
    have h2 : ‖W u‖^2≤(Real.sqrt C*‖u‖)^2 := by
      rwa [mul_pow,Real.sq_sqrt hC]
    exact le_of_sq_le_sq h2 (by positivity)
  exact ⟨W.mkContinuous (Real.sqrt C) hbound,C,hC,
    fun u => (h u).1.coeFn_toLp,hnorm⟩


set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem continuumPotentialMultiplier (mol : Molecule) :
    ∃ (W : ContinuumH1 →L[ℂ] ContinuumL2) (C : ℝ), 0≤C ∧
      (∀ u, W u=ᵐ[volume] (fun x => mol.potential x • continuumH1Jet none u x)) ∧
      (∀ u, ‖W u‖^2≤C*∑ i : Fin 3, ‖continuumH1Jet (some i) u‖^2) := by
  exact continuumPotentialMultiplier_kinetic_generic mol continuumH1Jet
    (fun u => hasH1Gradient_sobolevSpace u) continuumH1_normSq

end MolecularGround
