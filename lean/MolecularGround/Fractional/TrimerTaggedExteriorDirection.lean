module

public import MolecularGround.Fractional.TrimerTaggedSpectatorHessian
public import MolecularGround.Fractional.TrimerTaggedSpectatorPairing
public import MolecularGround.Fractional.TrimerNeutralExteriorWeak

/-! The actual exterior ionic floor before scalarizing the tagged vector. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

private theorem exteriorTagged_pair {mol : Molecule} {s : State mol 3} (x : R3)
    {u l : TaggedSpace 2} {m : Spins 3 → Config 2 → ℂ}
    (hu : ∀ σ, HasH2Laplacian (fun y => Real.sqrt 3 • s.ψ σ (putAt 0 x y))
      (fun p y => Real.sqrt 3 • s.grad σ ((oneLeaves (0 : Fin 3)) (.inr p.1),p.2) (putAt 0 x y)) (m σ))
    (hU : ∀ᵐ y, ∀ σ, u y σ = Real.sqrt 3 • s.ψ σ (putAt 0 x y))
    (hL : ∀ᵐ y, ∀ σ, l y σ = spectatorDifferential mol (oneAt x) s.energy
      (fun z => Real.sqrt 3 • s.ψ σ (putAt 0 x z)) (m σ) y) :
    ‖u‖ ^ 2 = 3 * (∫ y, ‖s.spinor (putAt 0 x y)‖ ^ 2) ∧
      ⟪u,l⟫_ℝ = 6 * (∫ y, stayingFormDensity s 0 (putAt 0 x y)) := by
  let U (σ : Spins 3) (y : Config 2) := Real.sqrt 3 • s.ψ σ (putAt 0 x y)
  let G (σ : Spins 3) (p : Fin 2 × Fin 3) (y : Config 2) :=
    Real.sqrt 3 • s.grad σ ((oneLeaves (0 : Fin 3)) (.inr p.1),p.2) (putAt 0 x y)
  have hPow (a : ℂ) : ‖Real.sqrt 3 • a‖ ^ 2 = 3 * ‖a‖ ^ 2 := by
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
  constructor
  · rw [Lp.norm_def,toReal_eLpNorm_sq (Lp.memLp u),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hU] with y hy
    simp only [EuclideanSpace.norm_sq_eq,hy,hPow,State.spinor,Finset.mul_sum]
  · rw [L2.inner_def]
    have hPair : (∫ y, ⟪u y,l y⟫_ℝ) = ∑ σ,
        ∫ y, ⟪U σ y,spectatorDifferential mol (oneAt x) s.energy (U σ) (m σ) y⟫_ℝ := by
      rw [← integral_finsetSum _ fun σ _ => integrable_inner_of_memLp (hu σ).hasH1Gradient.memLp
        (spectatorDifferential_memLp (mol := mol) (oneAt x) s.energy (hu σ))]
      apply integral_congr_ae
      filter_upwards [hU,hL] with y hUy hLy
      simp only [real_inner_eq_re_inner ℂ,PiLp.inner_apply,hUy,hLy]
    rw [hPair]
    let q (σ : Spins 3) (y : Config 2) := ((1 / 2 : ℝ) * ∑ p, ‖G σ p y‖^2) +
      (mol.coulombEnergy (putAt 0 x y) - s.energy) * ‖U σ y‖ ^ 2
    have hTag (σ : Spins 3) : Integrable (fun y => mol.tagEnergy (oneAt x) y * ‖U σ y‖^2) := by
      have H := integrable_inner_of_memLp (hu σ).hasH1Gradient.memLp
        (spectatorDifferential_memLp (mol := mol) (oneAt x) s.energy (hu σ))
      have hW : Integrable (fun y => (mol.coulombEnergy (putAt 0 x y) - s.energy) * ‖U σ y‖^2) := by
        have hE := (integrable_inner_of_memLp (hu σ).hasH1Gradient.memLp (hu σ).memLp_laplacian).add H
        refine (hE.const_mul (1/2 : ℝ)).congr (.of_forall fun y => ?_)
        simp only [U, Pi.add_apply, spectatorDifferential, inner_add_right, inner_neg_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        rw [show mol.coulombEnergy (putAt 0 x y) = _ from coulombEnergy_join mol (oneLeaves 0) (oneAt x) y]
        ring
      refine ((hW.sub ((hu σ).hasH1Gradient.integrable_coulomb mol)).add
        ((hu σ).hasH1Gradient.integrable_sq.const_mul s.energy)).congr (.of_forall fun y => ?_)
      simp only [U,Pi.sub_apply,Pi.add_apply]
      rw [show mol.coulombEnergy (putAt 0 x y) = _ from coulombEnergy_join mol (oneLeaves 0) (oneAt x) y]
      ring
    have hq (σ : Spins 3) : Integrable (q σ) := by
      have h : HasH1Gradient (U σ) (G σ) := (hu σ).hasH1Gradient
      refine (((h.integrable_kinetic.add (h.integrable_coulomb mol)).add (hTag σ)).sub
        (h.integrable_sq.const_mul s.energy)).congr (.of_forall fun y => ?_)
      dsimp only [q,U,G,Pi.sub_apply,Pi.add_apply]
      rw [show mol.coulombEnergy (putAt 0 x y) = _ from coulombEnergy_join mol (oneLeaves 0) (oneAt x) y]
      ring
    have hqi (σ : Spins 3) :
        2 * (∫ y, q σ y) = ∫ y, ⟪U σ y,spectatorDifferential mol (oneAt x) s.energy (U σ) (m σ) y⟫_ℝ := by
      rw [spectatorDifferential_pair (oneAt x) s.energy (hu σ)]
      congr 1
      have h : HasH1Gradient (U σ) (G σ) := (hu σ).hasH1Gradient
      change (∫ y, q σ y) = energyForm mol (U σ) (G σ) +
        (∫ y, mol.tagEnergy (oneAt x) y * ‖U σ y‖^2) - s.energy * (∫ y, ‖U σ y‖^2)
      let f := fun y => (1 / 2 : ℝ) * ∑ p, ‖G σ p y‖ ^ 2 + mol.coulombEnergy y * ‖U σ y‖ ^ 2
      let t := fun y => mol.tagEnergy (oneAt x) y * ‖U σ y‖ ^ 2
      let en := fun y => s.energy * ‖U σ y‖ ^ 2
      have hf : Integrable f := h.integrable_kinetic.add (h.integrable_coulomb mol)
      have ht : Integrable t := hTag σ
      have hen : Integrable en := h.integrable_sq.const_mul s.energy
      calc
        (∫ y, q σ y) = ∫ y, (f + t - en) y := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro y
          simp only [q,f,t,en,Pi.add_apply,Pi.sub_apply]
          rw [show mol.coulombEnergy (putAt 0 x y) = _ from coulombEnergy_join mol (oneLeaves 0) (oneAt x) y]
          ring
        _ = _ := by
          simp only [Pi.sub_apply]
          rw [integral_sub (hf.add ht) hen]
          simp only [Pi.add_apply]
          rw [integral_add hf ht]
          change _ - (∫ y, s.energy * ‖U σ y‖ ^ 2) = _
          rw [integral_const_mul]
          rfl
    simp_rw [← hqi]
    rw [← Finset.mul_sum,← integral_finsetSum _ fun σ _ => hq σ, ← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    simp only [q,U,G,hPow,stayingFormDensity,EuclideanSpace.norm_sq_eq,State.spinor]
    simp_rw [Finset.sum_add_distrib,← mul_assoc,← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun σ (p : Fin 2 × Fin 3) =>
      ‖s.grad σ ((oneLeaves (0 : Fin 3)) (.inr p.1),p.2) (putAt 0 x y)‖ ^ 2)]
    ring

/-- The true physical tagged vector has a weak exterior source bounded
below by the same ionic monopole floor as the scalar density. -/
theorem eventually_taggedExterior_direction :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ i, ‖g.position i‖ ≤ D) →
      ∀ (s : State g.molecule 3) (ion : State g.molecule 2), s.IsGround → ion.IsGround →
      ∃ (F l : R3 → TaggedSpace 2) (G : Fin 3 → R3 → TaggedSpace 2),
        Continuous F ∧ F =ᵐ[volume] taggedFiber s ∧ HasH2Laplacian F G l ∧
        ∀ᵐ x ∂volume, 2 * D ≤ ‖x‖ → 4 / ‖x‖ ≤ δ →
          2 * neutralExteriorPotential s ion C D x * ‖F x‖ ^ 2 ≤ ⟪F x,l x⟫_ℝ := by
  obtain ⟨C,δ,hC,hδ,hFloor⟩ := eventually_actualTaggedExteriorIonicForm
  refine ⟨C,δ,hC,hδ,?_⟩
  filter_upwards [hFloor] with D hFloor g hg s ion hs hi
  let e := oneLeaves (0 : Fin 3)
  obtain ⟨M,F,hFc,hFae,hF₂,hM,hSat,hSum⟩ := neutralTaggedHessian hs
  let L := fun X => ∑ i : Fin 3, M (0,i) (0,i) X
  let l := fun x => Real.sqrt 3 • configurationTaggedFiber 0 L x
  refine ⟨F,l,_,hFc,hFae,hF₂,?_⟩
  have hLM : MemLp L 2 volume := memLp_finsetSum _ fun i _ => (hM (0,i)).memLp_gradient (0,i)
  have hL₀ := configurationTaggedFiber_coe_ae 0 hLM
  have hE := measurePreserving_oneAt.quasiMeasurePreserving.ae (e.ae_join_staying hSum)
  have hFL := measurePreserving_oneAt.quasiMeasurePreserving.ae (hFloor g hg e s ion hi)
  have hSl := measurePreserving_oneAt.quasiMeasurePreserving.ae (s.exists_slice e)
  filter_upwards [hFae,taggedFiber_coe s,hL₀,hSat,hE,hFL,hSl]
    with x hxF hxU hxL hxSat hxE hxFLO hxSl hR hGap
  have hp : pos (oneAt x) 0 = x := by ext i; rfl
  have hFF : ∀ᵐ y, ∀ σ, F x y σ = Real.sqrt 3 • s.ψ σ (putAt 0 x y) := by
    rw [hxF]
    filter_upwards [hxU] with y hy σ
    rw [hy]
    norm_num [PiLp.smul_apply,State.spinor]
  let m : Spins 3 → Config 2 → ℂ := fun σ y => Real.sqrt 3 •
    (∑ p : Fin 2 × Fin 3, M (e (.inr p.1),p.2) (e (.inr p.1),p.2) (putAt 0 x y) σ)
  have hLL : ∀ᵐ y, ∀ σ, l x y σ = spectatorDifferential g.molecule (oneAt x) s.energy
      (fun z => Real.sqrt 3 • s.ψ σ (putAt 0 x z)) (m σ) y := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt 3) (configurationTaggedFiber 0 L x),hxL,hxE]
      with y hsm hLy hyE σ
    let W := g.molecule.coulombEnergy y + g.molecule.tagEnergy (oneAt x) y - s.energy
    let Λ := ∑ p : Fin 2 × Fin 3, M (e (.inr p.1),p.2) (e (.inr p.1),p.2) (putAt 0 x y) σ
    have hCoul : g.molecule.coulombEnergy (putAt 0 x y) =
        g.molecule.coulombEnergy y + g.molecule.tagEnergy (oneAt x) y :=
      coulombEnergy_join g.molecule e (oneAt x) y
    let p := EuclideanSpace.proj (𝕜 := ℂ) σ
    have hAct : (2 * W) • s.ψ σ (putAt 0 x y) = L (putAt 0 x y) σ + Λ := by
      have h := congrArg p hyE
      change p ((2 * (g.molecule.coulombEnergy (putAt 0 x y) - s.energy)) •
        s.spinor (putAt 0 x y)) = p (L (putAt 0 x y) + ∑ q : Fin 2 × Fin 3,
          M (e (.inr q.1),q.2) (e (.inr q.1),q.2) (putAt 0 x y)) at h
      rw [hCoul,map_add,map_sum] at h
      exact h
    have hAct' : Real.sqrt 3 • L (putAt 0 x y) σ = Real.sqrt 3 •
        ((2 * W) • s.ψ σ (putAt 0 x y) - Λ) :=
      congrArg (fun z : ℂ => Real.sqrt 3 • z) (eq_sub_of_add_eq hAct.symm)
    change ((Real.sqrt 3 • configurationTaggedFiber 0 L x) y) σ = _
    rw [hsm,Pi.smul_apply,PiLp.smul_apply,hLy,hAct']
    change Real.sqrt 3 • ((2 * W) • s.ψ σ (putAt 0 x y) - Λ) =
      -(Real.sqrt 3 • Λ) + (2 * W) • (Real.sqrt 3 • s.ψ σ (putAt 0 x y))
    module
  obtain ⟨hMass,hInner⟩ := exteriorTagged_pair x hxSat hFF hLL
  have hX := hxFLO (hp ▸ hR) (hp ▸ hGap)
  have h := taggedForm_sum_spin s 0 (oneAt x) hxSl
    (neutralExteriorPotential s ion C D x) (by simpa only [neutralExteriorPotential,hp] using hX)
  change neutralExteriorPotential s ion C D x * (∫ y, ‖s.spinor (putAt 0 x y)‖ ^ 2) ≤
    (∫ y, stayingFormDensity s 0 (putAt 0 x y)) at h
  rw [hMass,hInner]
  change 2 * neutralExteriorPotential s ion C D x * (3 * ∫ y, ‖s.spinor (putAt 0 x y)‖ ^ 2) ≤
    6 * ∫ y, stayingFormDensity s 0 (putAt 0 x y)
  linarith only [h]

end MolecularGround.Fractional.ReciprocalCrossing
