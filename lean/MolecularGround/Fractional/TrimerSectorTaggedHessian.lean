module

public import MolecularGround.Fractional.TrimerTaggedH2Curry
public import MolecularGround.Fractional.TrimerTaggedPhysicalContinuity
public import MolecularGround.Fractional.TrimerNeutralDensityFloor

/-! The actual neutral tagged vector and its spectator slices use a single
configuration Hessian and the same physical ground equation. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

private theorem hasH2_of_gradient_derivatives {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℂ} {G : ι → EuclideanSpace ℝ ι → ℂ}
    {M : ι → ι → EuclideanSpace ℝ ι → ℂ}
    (hf : HasH1Gradient f G) (hM : ∀ i, HasH1Gradient (G i) (M i)) :
    HasH2Laplacian f G (fun y => ∑ i, M i i y) := by
  refine ⟨hf, memLp_finsetSum _ fun i _ => (hM i).memLp_gradient i, fun η hη => ?_⟩
  simp_rw [laplacian_eq_sum_partialDeriv hη.smooth, Finset.sum_smul, Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ =>
      L2Limit.integrable_smul ((hη.partialDeriv i).partialDeriv i).memLp hf.memLp),
    integral_finsetSum _ fun i _ => L2Limit.integrable_smul hη.memLp ((hM i).memLp_gradient i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [hf.weak _ (hη.partialDeriv i) i, (hM i).weak η hη i, neg_neg]

/-- An exact physical neutral H² source, with one normalized tagged vector
and the same spectator Laplacian for all spin components. -/
theorem sectorTaggedHessian {mol : Molecule} {n : ℕ} {s : State mol (n + 1)} (hs : s.IsGround) :
    ∃ (M : (Fin (n + 1) × Fin 3) → (Fin (n + 1) × Fin 3) → Config (n + 1) → EuclideanSpace ℂ (Spins (n + 1)))
      (F : R3 → TaggedSpace n),
      Continuous F ∧ (F =ᵐ[volume] taggedFiber s) ∧
      HasH2Laplacian F
        (fun i x => Real.sqrt (n + 1 : ℝ) • configurationTaggedFiber 0 (s.spinorGradient (0,i)) x)
        (fun x => Real.sqrt (n + 1 : ℝ) • configurationTaggedFiber 0
          (fun X => ∑ i : Fin 3, M (0,i) (0,i) X) x) ∧
      (∀ i, HasH1Gradient (s.spinorGradient i) (M i)) ∧
      (∀ᵐ x : R3, ∀ σ : Spins (n + 1),
        HasH2Laplacian (fun y => Real.sqrt (n + 1 : ℝ) • s.ψ σ (putAt 0 x y))
          (fun p y => Real.sqrt (n + 1 : ℝ) • s.grad σ ((oneLeaves (0 : Fin (n + 1))) (.inr p.1),p.2) (putAt 0 x y))
          (fun y => Real.sqrt (n + 1 : ℝ) • ∑ p : Fin n × Fin 3,
            M ((oneLeaves (0 : Fin (n + 1))) (.inr p.1),p.2)
              ((oneLeaves (0 : Fin (n + 1))) (.inr p.1),p.2) (putAt 0 x y) σ)) ∧
      ((fun X => (2 * (mol.coulombEnergy X - s.energy)) • s.spinor X) =ᵐ[volume]
        fun X => (∑ i : Fin 3, M (0,i) (0,i) X) +
          ∑ p : Fin n × Fin 3, M ((oneLeaves (0 : Fin (n + 1))) (.inr p.1),p.2)
            ((oneLeaves (0 : Fin (n + 1))) (.inr p.1),p.2) X) := by
  let e := oneLeaves (0 : Fin (n + 1))
  let U := fun x => Real.sqrt (n + 1 : ℝ) • configurationTaggedFiber 0 s.spinor x
  obtain ⟨M, hM, hSum, hTag⟩ := configurationTaggedFiber_hasH2 0 (neutralSpinor_groundH2 hs)
  obtain ⟨C, -, hCont⟩ := exists_configurationTaggedFiber_continuous
  obtain ⟨F₀, hF₀, hFae, -⟩ := hCont 0 (neutralSpinor_groundH2 hs)
  let F : R3 → TaggedSpace n := fun x => Real.sqrt (n + 1 : ℝ) • F₀ x
  have hEq : F =ᵐ[volume] U := hFae.mono fun x hx => congrArg (fun q => Real.sqrt (n + 1 : ℝ) • q) hx
  have hFU : U =ᵐ[volume] taggedFiber s := by
    filter_upwards [taggedSlice_mem s] with x hx
    rw [taggedFiber, dite_eq_left hx]
    change MemLp (fun y => s.spinor (putAt 0 x y)) 2 volume at hx
    norm_num [U, configurationTaggedFiber, dite_eq_left hx, taggedSlice]
    rfl
  have hU := hTag.const_smul (Real.sqrt (n + 1 : ℝ))
  have hF₂ : HasH2Laplacian F _ _ := ⟨hU.hasH1Gradient.congr_ae hEq,
    hU.memLp_laplacian, fun η hη => by
      rw [integral_congr_ae (hEq.mono fun x hx => congrArg (fun q => Δ η x • q) hx)]
      exact hU.weak η hη⟩
  refine ⟨M, F, (continuous_const (y := Real.sqrt (n + 1 : ℝ))).smul hF₀, hEq.trans hFU, hF₂, hM, ?_, ?_⟩
  · have hSlice₀ := ae_all_iff.2 fun σ => (s.hasH1Gradient σ).slice e
    have hSlice₁ := ae_all_iff.2 fun σ => ae_all_iff.2 fun i : Fin n × Fin 3 =>
      ((hM (e (.inr i.1), i.2)).clm ((EuclideanSpace.proj (𝕜 := ℂ) σ).restrictScalars ℝ)).slice e
    have hS₀ := measurePreserving_oneAt.quasiMeasurePreserving.ae hSlice₀
    have hS₁ := measurePreserving_oneAt.quasiMeasurePreserving.ae hSlice₁
    filter_upwards [hS₀,hS₁] with x hx hx'
    intro σ
    have hD : ∀ i : Fin n × Fin 3, HasH1Gradient
        (fun y => s.grad σ (e (.inr i.1),i.2) (putAt 0 x y))
        (fun p y => M (e (.inr i.1),i.2) (e (.inr p.1),p.2) (putAt 0 x y) σ) := hx' σ
    exact (hasH2_of_gradient_derivatives (hx σ) hD).const_smul (Real.sqrt (n + 1 : ℝ))
  · filter_upwards [hSum] with X hX
    rw [hX, e.sum_coordinates]
    simp only [e, oneLeaves_inl, Fintype.sum_prod_type, Fintype.sum_unique]

end MolecularGround.Fractional.ReciprocalCrossing
