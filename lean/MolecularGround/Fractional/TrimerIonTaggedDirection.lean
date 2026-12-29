module

public import MolecularGround.Fractional.TrimerSectorTaggedSpectatorPair
public import MolecularGround.Fractional.TrimerIonNormWeak

/-! The same physical ionic vector's directional exterior inequality. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem actualIonTagged_direction {D : ℝ} (g : EquilateralTrimer D)
    (s : State g.molecule 2) (hs : s.IsGround) :
    ∃ (F l : R3 → TaggedSpace 1) (G : Fin 3 → R3 → TaggedSpace 1),
      Continuous F ∧ F =ᵐ[volume] taggedFiber s ∧ HasH2Laplacian F G l ∧
      ∀ᵐ x ∂volume, 2 * ionSitePotential g s x * ‖F x‖ ^ 2 ≤ ⟪F x,l x⟫_ℝ := by
  let e := oneLeaves (0 : Fin 2)
  obtain ⟨M,F,hFc,hFae,hF₂,hM,hSat,hSum⟩ := sectorTaggedHessian hs
  let L := fun X => ∑ i : Fin 3, M (0,i) (0,i) X
  let l := fun x => Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) • configurationTaggedFiber 0 L x
  refine ⟨F,l,_,hFc,hFae,hF₂,?_⟩
  have hLM : MemLp L 2 volume := memLp_finsetSum _ fun i _ => (hM (0,i)).memLp_gradient (0,i)
  have hL₀ := configurationTaggedFiber_coe_ae 0 hLM
  have hE := measurePreserving_oneAt.quasiMeasurePreserving.ae (e.ae_join_staying hSum)
  have hSl := measurePreserving_oneAt.quasiMeasurePreserving.ae (s.exists_slice e)
  filter_upwards [hFae,taggedFiber_coe s,hL₀,hSat,hE,hSl]
    with x hxF hxU hxL hxSat hxE hxSl
  have hFF : ∀ᵐ y, ∀ σ, F x y σ = Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) • s.ψ σ (putAt 0 x y) := by
    rw [hxF]
    filter_upwards [hxU] with y hy σ
    rw [hy]
    norm_num [PiLp.smul_apply,State.spinor]
  let m : Spins 2 → Config 1 → ℂ := fun σ y => Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) •
    (∑ p : Fin 1 × Fin 3, M (e (.inr p.1),p.2) (e (.inr p.1),p.2) (putAt 0 x y) σ)
  have hLL : ∀ᵐ y, ∀ σ, l x y σ = spectatorDifferential g.molecule (oneAt x) s.energy
      (fun z => Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) • s.ψ σ (putAt 0 x z)) (m σ) y := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt ((↑(1 : ℕ) : ℝ) + 1)) (configurationTaggedFiber 0 L x),hxL,hxE]
      with y hsm hLy hyE σ
    let W := g.molecule.coulombEnergy y + g.molecule.tagEnergy (oneAt x) y - s.energy
    let Λ := ∑ p : Fin 1 × Fin 3, M (e (.inr p.1),p.2) (e (.inr p.1),p.2) (putAt 0 x y) σ
    have hCoul : g.molecule.coulombEnergy (putAt 0 x y) =
        g.molecule.coulombEnergy y + g.molecule.tagEnergy (oneAt x) y :=
      coulombEnergy_join g.molecule e (oneAt x) y
    let p := EuclideanSpace.proj (𝕜 := ℂ) σ
    have hAct : (2 * W) • s.ψ σ (putAt 0 x y) = L (putAt 0 x y) σ + Λ := by
      have h := congrArg p hyE
      change p ((2 * (g.molecule.coulombEnergy (putAt 0 x y) - s.energy)) •
        s.spinor (putAt 0 x y)) = p (L (putAt 0 x y) + ∑ q : Fin 1 × Fin 3,
          M (e (.inr q.1),q.2) (e (.inr q.1),q.2) (putAt 0 x y)) at h
      rw [hCoul,map_add,map_sum] at h
      exact h
    have hAct' : Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) • L (putAt 0 x y) σ = Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) •
        ((2 * W) • s.ψ σ (putAt 0 x y) - Λ) :=
      congrArg (fun z : ℂ => Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) • z) (eq_sub_of_add_eq hAct.symm)
    change ((Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) • configurationTaggedFiber 0 L x) y) σ = _
    rw [hsm,Pi.smul_apply,PiLp.smul_apply,hLy,hAct']
    change Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) • ((2 * W) • s.ψ σ (putAt 0 x y) - Λ) =
      -(Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) • Λ) + (2 * W) • (Real.sqrt ((↑(1 : ℕ) : ℝ) + 1) • s.ψ σ (putAt 0 x y))
    module
  obtain ⟨hMass,hInner⟩ := sectorTagged_spectatorPair (n := 1) (s := s) x hxSat hFF hLL
  have hp : pos (oneAt x) 0 = x := by ext i; rfl
  have h := taggedForm_sum_spin s 0 (oneAt x) hxSl (ionSitePotential g s x) (by
    intro τ
    obtain ⟨t,ht,hg⟩ := hxSl τ
    have hh := ionSpectator_lower g s (oneAt x) t
    rw [State.energy_eq,State.normSq,hp] at hh
    have hu : t.ψ = _ := funext fun σ => funext (ht σ)
    have hG : t.grad = _ := funext fun σ => funext fun p => funext (hg σ p)
    rw [hu,hG] at hh
    exact hh)
  change ionSitePotential g s x * (∫ y, ‖s.spinor (putAt 0 x y)‖ ^ 2) ≤
    (∫ y, stayingFormDensity s 0 (putAt 0 x y)) at h
  rw [hMass,hInner]
  norm_num
  linarith only [h]

end MolecularGround.Fractional.ReciprocalCrossing
