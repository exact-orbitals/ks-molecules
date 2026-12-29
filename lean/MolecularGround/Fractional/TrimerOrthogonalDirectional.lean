module

public import MolecularGround.Fractional.TrimerTaggedSpectatorProfile

/-! Projected spectator diagonal and off-diagonal forcing in the exact
physical ionic complement. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- The exact Q directional lower bound follows from the unprojected
spectator form on QF and the norm of the projected off-diagonal source. -/
theorem ionicTaggedQ_directional_lower {mol : Molecule} {ion : State mol 2} (hi : ion.IsGround)
    {F l B : TaggedSpace 2} (p : TaggedSpectatorProfile F) (X : Config 1)
    {E b V S : ℝ}
    (hl : p.differential mol X E = l)
    (hB : B =ᵐ[volume] fun y => (mol.tagEnergy X y+b) • ionicTaggedProject ion F y)
    (hS : ‖ionicTaggedQ ion B‖ ≤ S)
    (hFloor : ∀ σ, let q := p.sub (TaggedSpectatorProfile.projected ion hi F)
      V * (∫ y, ‖q.wave σ y‖^2) ≤ energyForm mol (q.wave σ) (q.grad σ) +
        (∫ y, mol.tagEnergy X y * ‖q.wave σ y‖^2) - E * (∫ y, ‖q.wave σ y‖^2)) :
    let U := ionicTaggedQ ion F
    2 * (V * ‖U‖^2 - S * ‖U‖) ≤ ⟪U,ionicTaggedQ ion l⟫_ℝ := by
  let Q := ionicTaggedQ ion
  let P := ionicTaggedProject ion
  let U := F - P F
  let pr := TaggedSpectatorProfile.projected ion hi F
  let q := p.sub pr
  let r := Q B
  let A := q.differential mol X E
  let T := A + (2 : ℝ) • r
  have hU : Q F = U := by
    change ((ionicTaggedSpan ion)ᗮ).starProjection F = F - (ionicTaggedSpan ion).starProjection F
    rw [Submodule.starProjection_orthogonal_val]
  have hQQ (s : TaggedSpace 2) : Q (Q s) = Q s :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have hQP : Q (P F) = 0 := by
    change ((ionicTaggedSpan ion)ᗮ).starProjection ((ionicTaggedSpan ion).starProjection F) = 0
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _),sub_self]
  have hP : pr.differential mol X E = (2*(ion.energy-E-b)) • P F + (2:ℝ) • B :=
    TaggedSpectatorProfile.projected_differential ion hi F X E b hB
  have hL : l = A + ((2*(ion.energy-E-b)) • P F + (2:ℝ) • B) := by
    rw [← hl,← hP,show A = (p.sub pr).differential mol X E from rfl,
      TaggedSpectatorProfile.differential_sub,sub_add_cancel]
  have hReal (c : ℝ) (z : TaggedSpace 2) : Q (c • z) = c • Q z :=
    (Q.restrictScalars ℝ).map_smul c z
  have hQT : Q T = Q l := by
    dsimp only [T]
    rw [hL]
    simp only [map_add,hReal,hQP,smul_zero,zero_add,r,hQQ]
  have hOrth : U ∈ (ionicTaggedSpan ion)ᗮ := by rw [← hU]; exact Submodule.starProjection_apply_mem _ _
  have hPair : ⟪U,T⟫_ℝ = ⟪U,Q T⟫_ℝ := by
    have hh := ((ionicTaggedSpan ion)ᗮ).starProjection_inner_eq_zero T U hOrth
    change ⟪T-Q T,U⟫_ℂ = 0 at hh
    have hh' : ⟪T,U⟫_ℂ = ⟪Q T,U⟫_ℂ :=
      sub_eq_zero.mp (by simpa only [inner_sub_left] using hh)
    have hInner (a b : TaggedSpace 2) : ⟪a,b⟫_ℝ = (⟪a,b⟫_ℂ).re := by
      rw [L2.inner_def, L2.inner_def]
      have hi : Integrable (fun y => ⟪a y,b y⟫_ℂ) := L2.integrable_inner a b
      change (∫ y, ⟪a y,b y⟫_ℝ) = (∫ y, ⟪a y,b y⟫_ℂ).re
      have hPoint (v w : EuclideanSpace ℂ (Spins 3)) : ⟪v,w⟫_ℝ = (⟪v,w⟫_ℂ).re := by
        simp only [PiLp.inner_apply]
        change ∑ i, ⟪v i,w i⟫_ℝ = Complex.reCLM (∑ i, ⟪v i,w i⟫_ℂ)
        rw [map_sum]
        rfl
      simp only [hPoint]
      exact Complex.reCLM.integral_comp_comm hi
    calc
      ⟪U,T⟫_ℝ = ⟪T,U⟫_ℝ := real_inner_comm _ _
      _ = ⟪Q T,U⟫_ℝ := by rw [hInner,hInner,hh']
      _ = ⟪U,Q T⟫_ℝ := real_inner_comm _ _
  have hTcoe : ∀ᵐ y, ∀ σ, T y σ =
      spectatorDifferential mol X E (q.wave σ) (q.lap σ) y + (2:ℝ) • r y σ := by
    filter_upwards [Lp.coeFn_add A ((2:ℝ) • r), Lp.coeFn_smul (2:ℝ) r,
      q.differential_coe_ae mol X E] with y hy hsm hA
    intro σ
    change (A + (2:ℝ) • r) y σ = _
    rw [hy,Pi.add_apply,PiLp.add_apply,hsm,Pi.smul_apply,PiLp.smul_apply,hA]
  have h := taggedDirectionalLower X E V S q.isH2 q.coe_ae hTcoe hFloor hS
  change 2 * (V*‖U‖^2-S*‖U‖) ≤ ⟪U,T⟫_ℝ at h
  rw [hPair,hQT] at h
  change 2 * (V*‖Q F‖^2-S*‖Q F‖) ≤ ⟪Q F,Q l⟫_ℝ
  rwa [hU]

end MolecularGround.Fractional.ReciprocalCrossing
