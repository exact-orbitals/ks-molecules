module

public import MolecularGround.Fractional.TrimerSectorTaggedHessian
public import MolecularGround.Fractional.TrimerTaggedSpectatorPairing
public import MolecularGround.Fractional.TrimerNeutralExteriorWeak

/-! Exact Hilbert pairing with the spectator form in any positive sector. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem sectorTagged_spectatorPair {mol : Molecule} {n : ℕ} {s : State mol (n + 1)} (x : R3)
    {u l : TaggedSpace n} {m : Spins (n + 1) → Config n → ℂ}
    (hu : ∀ σ, HasH2Laplacian (fun y => Real.sqrt (n + 1 : ℝ) • s.ψ σ (putAt 0 x y))
      (fun p y => Real.sqrt (n + 1 : ℝ) • s.grad σ ((oneLeaves (0 : Fin (n + 1))) (.inr p.1),p.2) (putAt 0 x y)) (m σ))
    (hU : ∀ᵐ y, ∀ σ, u y σ = Real.sqrt (n + 1 : ℝ) • s.ψ σ (putAt 0 x y))
    (hL : ∀ᵐ y, ∀ σ, l y σ = spectatorDifferential mol (oneAt x) s.energy
      (fun z => Real.sqrt (n + 1 : ℝ) • s.ψ σ (putAt 0 x z)) (m σ) y) :
    ‖u‖ ^ 2 = (n + 1 : ℝ) * (∫ y, ‖s.spinor (putAt 0 x y)‖ ^ 2) ∧
      ⟪u,l⟫_ℝ = (2 * (n + 1 : ℝ)) * (∫ y, stayingFormDensity s 0 (putAt 0 x y)) := by
  let U (σ : Spins (n + 1)) (y : Config n) := Real.sqrt (n + 1 : ℝ) • s.ψ σ (putAt 0 x y)
  let G (σ : Spins (n + 1)) (p : Fin n × Fin 3) (y : Config n) :=
    Real.sqrt (n + 1 : ℝ) • s.grad σ ((oneLeaves (0 : Fin (n + 1))) (.inr p.1),p.2) (putAt 0 x y)
  have hPow (a : ℂ) : ‖Real.sqrt (n + 1 : ℝ) • a‖ ^ 2 = (n + 1 : ℝ) * ‖a‖ ^ 2 := by
    rw [norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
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
    let q (σ : Spins (n + 1)) (y : Config n) := ((1 / 2 : ℝ) * ∑ p, ‖G σ p y‖^2) +
      (mol.coulombEnergy (putAt 0 x y) - s.energy) * ‖U σ y‖ ^ 2
    have hTag (σ : Spins (n + 1)) : Integrable (fun y => mol.tagEnergy (oneAt x) y * ‖U σ y‖^2) := by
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
    have hq (σ : Spins (n + 1)) : Integrable (q σ) := by
      have h : HasH1Gradient (U σ) (G σ) := (hu σ).hasH1Gradient
      refine (((h.integrable_kinetic.add (h.integrable_coulomb mol)).add (hTag σ)).sub
        (h.integrable_sq.const_mul s.energy)).congr (.of_forall fun y => ?_)
      dsimp only [q,U,G,Pi.sub_apply,Pi.add_apply]
      rw [show mol.coulombEnergy (putAt 0 x y) = _ from coulombEnergy_join mol (oneLeaves 0) (oneAt x) y]
      ring
    have hqi (σ : Spins (n + 1)) :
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
    rw [Finset.sum_comm (f := fun σ (p : Fin n × Fin 3) =>
      ‖s.grad σ ((oneLeaves (0 : Fin (n + 1))) (.inr p.1),p.2) (putAt 0 x y)‖ ^ 2)]
    ring

end MolecularGround.Fractional.ReciprocalCrossing
