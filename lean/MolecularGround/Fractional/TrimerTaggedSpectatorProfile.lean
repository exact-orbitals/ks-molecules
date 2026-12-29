module

public import MolecularGround.Fractional.TrimerIonicProjectorFormula
public import MolecularGround.Fractional.TrimerTaggedSpectatorPairing

/-! Exact H² spin components of a tagged spectator vector and its
two-electron differential. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- The exact physical spin components with their spectator weak derivatives. -/
structure TaggedSpectatorProfile (F : TaggedSpace 2) where
  wave : Spins 3 → Config 2 → ℂ
  grad : Spins 3 → Fin 2 × Fin 3 → Config 2 → ℂ
  lap : Spins 3 → Config 2 → ℂ
  isH2 : ∀ σ, HasH2Laplacian (wave σ) (grad σ) (lap σ)
  coe_ae : ∀ᵐ y, ∀ σ, F y σ = wave σ y

namespace TaggedSpectatorProfile

variable {F Z : TaggedSpace 2}

/-- The scalar L² representative on one spin component. -/
theorem toLp_eq_taggedScalar (p : TaggedSpectatorProfile F) (σ : Spins 3) :
    (p.isH2 σ).hasH1Gradient.memLp.toLp (p.wave σ) = taggedScalar F σ := by
  apply Lp.ext
  filter_upwards [(p.isH2 σ).hasH1Gradient.memLp.coeFn_toLp,taggedScalar_ae F σ,p.coe_ae]
    with y hy hT hF
  rw [hy,hT,hF σ]

/-- Subtraction preserves the exact scalar representatives and their
spectator equations. -/
def sub (p : TaggedSpectatorProfile F) (q : TaggedSpectatorProfile Z) :
    TaggedSpectatorProfile (F-Z) where
  wave := fun σ y => p.wave σ y - q.wave σ y
  grad := fun σ i y => p.grad σ i y - q.grad σ i y
  lap := fun σ y => p.lap σ y - q.lap σ y
  isH2 := fun σ => (p.isH2 σ).sub (q.isH2 σ)
  coe_ae := by
    filter_upwards [Lp.coeFn_sub F Z,p.coe_ae,q.coe_ae] with y hy hp hq
    intro σ
    simp only [hy,Pi.sub_apply,PiLp.sub_apply,hp,hq]

/-- The two-electron differential as a vector in the original spectator
Hilbert space. -/
def differential (p : TaggedSpectatorProfile F) (mol : Molecule) (X : Config 1) (E : ℝ) :
    TaggedSpace 2 :=
  let s := fun y => (WithLp.toLp 2 fun σ =>
    spectatorDifferential mol X E (p.wave σ) (p.lap σ) y : EuclideanSpace ℂ (Spins 3))
  (MemLp.of_eval_piLp (fun σ => spectatorDifferential_memLp X E (p.isH2 σ))).toLp s

theorem differential_coe_ae (p : TaggedSpectatorProfile F) (mol : Molecule)
    (X : Config 1) (E : ℝ) :
    ∀ᵐ y, ∀ σ, p.differential mol X E y σ =
      spectatorDifferential mol X E (p.wave σ) (p.lap σ) y := by
  let s := fun y => (WithLp.toLp 2 fun σ =>
    spectatorDifferential mol X E (p.wave σ) (p.lap σ) y : EuclideanSpace ℂ (Spins 3))
  have h : MemLp s 2 volume := MemLp.of_eval_piLp fun σ =>
    spectatorDifferential_memLp X E (p.isH2 σ)
  filter_upwards [h.coeFn_toLp] with y hy
  intro σ
  change (h.toLp s) y = s y at hy
  change (h.toLp s) y σ = _
  rw [hy]

theorem differential_sub (p : TaggedSpectatorProfile F) (q : TaggedSpectatorProfile Z)
    (mol : Molecule) (X : Config 1) (E : ℝ) :
    (p.sub q).differential mol X E = p.differential mol X E - q.differential mol X E := by
  apply Lp.ext
  filter_upwards [(p.sub q).differential_coe_ae mol X E,p.differential_coe_ae mol X E,
    q.differential_coe_ae mol X E,Lp.coeFn_sub (p.differential mol X E)
      (q.differential mol X E)] with y hy hp hq hS
  ext σ
  change (p.sub q).differential mol X E y σ =
    ((p.differential mol X E - q.differential mol X E) y) σ
  rw [hy,hS,Pi.sub_apply,PiLp.sub_apply,hp,hq]
  simp only [spectatorDifferential,sub,smul_sub]
  abel


theorem ionicTaggedRaw_apply_joinSpin {mol : Molecule} (ion : State mol 2)
    (τ υ : Spins 1) (σ : Spins 2) (z : Config 2) :
    ionicTaggedRaw ion τ z ((oneLeaves (0 : Fin 3)).joinSpin (υ,σ)) =
      if υ = τ then ion.ψ σ z else 0 := by
  simp [ionicTaggedRaw]

/-- The exact finite-rank projection of a spectator vector has the ionic
ground equation in every spin component. -/
def projected {mol : Molecule} (ion : State mol 2) (hion : ion.IsGround)
    (F : TaggedSpace 2) : TaggedSpectatorProfile (ionicTaggedProject ion F) := by
  classical
  let e := oneLeaves (0 : Fin 3)
  let a := fun σ : Spins 3 => ionicTaggedAmplitude ion (e.joinSpin.symm σ).1 F
  let f := fun σ y => a σ • ion.ψ (e.joinSpin.symm σ).2 y
  let G := fun σ i y => a σ • ion.grad (e.joinSpin.symm σ).2 i y
  let L := fun σ y => (2*(mol.coulombEnergy y-ion.energy)) • f σ y
  have hI (σ : Spins 2) : IsH2Solution mol ion.energy (ion.ψ σ) (ion.grad σ) :=
    (ion.hasH1Gradient σ).hasH2Laplacian_of_equation fun _ hη =>
      ion.equation hion.2.le hion.excess_eq_zero σ hη
  refine ⟨f,G,L,fun σ => ?_,?_⟩
  · let q := (e.joinSpin.symm σ).2
    have h := (show HasH2Laplacian _ _ _ from hI q).clm (complexMult (a σ))
    have hL : (fun y => complexMult (a σ) ((2*(mol.coulombEnergy y-ion.energy)) • ion.ψ q y)) =
        L σ := by
      funext y
      change a σ • ((2*(mol.coulombEnergy y-ion.energy)) • ion.ψ q y) =
        (2*(mol.coulombEnergy y-ion.energy)) • (a σ • ion.ψ q y)
      exact smul_comm _ _ _
    rw [hL] at h
    exact h
  · rw [ionicTaggedProject_eq_sum ion hion.1 F]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun τ => ionicTaggedAmplitude ion τ F • ionicTaggedEmbed ion τ),
      ae_all_iff.2 fun τ => Lp.coeFn_smul (ionicTaggedAmplitude ion τ F) (ionicTaggedEmbed ion τ),
      ae_all_iff.2 fun τ => (ionicTaggedRaw_memLp ion τ).coeFn_toLp] with y hy hsm hraw
    intro σ
    let τ := (e.joinSpin.symm σ).1
    let υ := (e.joinSpin.symm σ).2
    have hσ : σ = e.joinSpin (τ,υ) := (e.joinSpin.apply_symm_apply σ).symm
    conv_lhs => rw [hy,Finset.sum_apply]
    change (∑ i : Spins 1, (ionicTaggedAmplitude ion i F • ionicTaggedEmbed ion i) y) σ = _
    let L := (EuclideanSpace.proj (𝕜 := ℂ) σ)
    change L (∑ i : Spins 1, (ionicTaggedAmplitude ion i F • ionicTaggedEmbed ion i) y) = _
    rw [map_sum,Finset.sum_eq_single τ]
    · rw [hsm τ,Pi.smul_apply]
      have he : ionicTaggedEmbed ion τ y = ionicTaggedRaw ion τ y := hraw τ
      rw [he]
      change ionicTaggedAmplitude ion τ F • ionicTaggedRaw ion τ y σ = _
      conv_lhs => rw [hσ,ionicTaggedRaw_apply_joinSpin,ite_eq_left rfl]
    · intro i _ hi
      rw [hsm i,Pi.smul_apply]
      have he : ionicTaggedEmbed ion i y = ionicTaggedRaw ion i y := hraw i
      rw [he]
      change ionicTaggedAmplitude ion i F • ionicTaggedRaw ion i y σ = _
      rw [hσ,ionicTaggedRaw_apply_joinSpin,ite_eq_right hi.symm,smul_zero]
    · simp

/-- On the ionic projection, its spectator differential consists of the
ionic energy plus the tagged multiplier. -/
theorem projected_differential {mol : Molecule} (ion : State mol 2) (hion : ion.IsGround)
    (F : TaggedSpace 2) (X : Config 1) (E b : ℝ) {A : TaggedSpace 2}
    (hA : A =ᵐ[volume] fun y => (mol.tagEnergy X y+b) • ionicTaggedProject ion F y) :
    (projected ion hion F).differential mol X E =
      (2 * (ion.energy-E-b)) • ionicTaggedProject ion F + (2 : ℝ) • A := by
  let p := projected ion hion F
  let a : ℝ := 2*(ion.energy-E-b)
  let V := ionicTaggedProject ion F
  apply Lp.ext
  filter_upwards [p.differential_coe_ae mol X E,p.coe_ae,hA,
    Lp.coeFn_add (a • V) ((2:ℝ) • A),Lp.coeFn_smul a V,
    Lp.coeFn_smul (2:ℝ) A] with y hy hp hAy hAdd hsm hsm'
  ext σ
  change p.differential mol X E y σ = (a • V + (2:ℝ) • A) y σ
  rw [hy,hAdd,Pi.add_apply,PiLp.add_apply,hsm,hsm',Pi.smul_apply,
    Pi.smul_apply,hAy,PiLp.smul_apply,PiLp.smul_apply,PiLp.smul_apply,hp]
  have hL : p.lap σ y = (2*(mol.coulombEnergy y-ion.energy)) • p.wave σ y := rfl
  rw [spectatorDifferential,hL]
  dsimp only [a]
  module

end TaggedSpectatorProfile

end MolecularGround.Fractional.ReciprocalCrossing
