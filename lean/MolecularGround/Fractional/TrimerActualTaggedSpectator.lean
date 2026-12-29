module

public import MolecularGround.Fractional.TrimerTaggedSpectatorProfile
public import MolecularGround.Fractional.TrimerTaggedSpectatorHessian

/-! The physical tagged weak Laplacian is the exact configuration
spectator Hamiltonian evaluated on the same normalized tagged vector. -/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- The actual continuous neutral vector and its weak tagged Laplacian
come from one full configuration Hessian. -/
theorem neutralTaggedSpectatorEquation {mol : Molecule} {s : State mol 3} (hs : s.IsGround) :
    ∃ (F l : R3 → TaggedSpace 2) (G : Fin 3 → R3 → TaggedSpace 2),
      Continuous F ∧ F =ᵐ[volume] taggedFiber s ∧ HasH2Laplacian F G l ∧
      ∀ᵐ x, ∃ p : TaggedSpectatorProfile (F x), p.differential mol (oneAt x) s.energy = l x := by
  obtain ⟨M,F,hFc,hF,hF₂,hM,hSat,hSum⟩ := neutralTaggedHessian hs
  let e := oneLeaves (0 : Fin 3)
  let L := fun X => ∑ i : Fin 3, M (0,i) (0,i) X
  let l := fun x => Real.sqrt 3 • configurationTaggedFiber 0 L x
  refine ⟨F,l,_,hFc,hF,hF₂,?_⟩
  have hLM : MemLp L 2 volume := memLp_finsetSum _ fun i _ => (hM (0,i)).memLp_gradient (0,i)
  have hL := configurationTaggedFiber_coe_ae 0 hLM
  have hE := measurePreserving_oneAt.quasiMeasurePreserving.ae (e.ae_join_staying hSum)
  filter_upwards [hF,taggedFiber_coe s,hL,hSat,hE] with x hxF hxA hxL hxSat hxE
  have hPrec : ∀ᵐ y, ∀ σ, F x y σ = Real.sqrt 3 • s.ψ σ (putAt 0 x y) := by
    rw [hxF]
    filter_upwards [hxA] with y hy
    intro σ
    rw [hy]
    norm_num [PiLp.smul_apply,State.spinor]
  let p : TaggedSpectatorProfile (F x) :=
    ⟨fun σ y => Real.sqrt 3 • s.ψ σ (putAt 0 x y),
      fun σ i y => Real.sqrt 3 • s.grad σ (e (.inr i.1),i.2) (putAt 0 x y),
      fun σ y => Real.sqrt 3 • ∑ i : Fin 2 × Fin 3,
        M (e (.inr i.1),i.2) (e (.inr i.1),i.2) (putAt 0 x y) σ, hxSat, hPrec⟩
  refine ⟨p, Lp.ext ?_⟩
  filter_upwards [p.differential_coe_ae mol (oneAt x) s.energy,
    Lp.coeFn_smul (Real.sqrt 3) (configurationTaggedFiber 0 L x),hxL,hxE]
    with y hy hℓ hyL hyE
  ext σ
  let W := mol.coulombEnergy y + mol.tagEnergy (oneAt x) y - s.energy
  let Λ := ∑ i : Fin 2 × Fin 3, M (e (.inr i.1),i.2) (e (.inr i.1),i.2) (putAt 0 x y) σ
  have hW : mol.coulombEnergy (putAt 0 x y) =
      mol.coulombEnergy y + mol.tagEnergy (oneAt x) y := coulombEnergy_join mol e (oneAt x) y
  let Pσ := EuclideanSpace.proj (𝕜 := ℂ) σ
  have hAct : (2*W) • s.ψ σ (putAt 0 x y) = L (putAt 0 x y) σ + Λ := by
    have h := congrArg Pσ hyE
    change Pσ ((2 * (mol.coulombEnergy (putAt 0 x y) - s.energy)) •
      s.spinor (putAt 0 x y)) = Pσ (L (putAt 0 x y) +
        ∑ q : Fin 2 × Fin 3, M (e (.inr q.1),q.2) (e (.inr q.1),q.2) (putAt 0 x y)) at h
    rw [hW,map_add,map_sum] at h
    exact h
  change p.differential mol (oneAt x) s.energy y σ =
    (Real.sqrt 3 • configurationTaggedFiber 0 L x) y σ
  rw [hy,hℓ,Pi.smul_apply,PiLp.smul_apply,hyL]
  change -(Real.sqrt 3 • Λ) + (2*W) • (Real.sqrt 3 • s.ψ σ (putAt 0 x y)) =
    Real.sqrt 3 • L (putAt 0 x y) σ
  rw [smul_comm (2*W),hAct]
  module

end MolecularGround.Fractional.ReciprocalCrossing
