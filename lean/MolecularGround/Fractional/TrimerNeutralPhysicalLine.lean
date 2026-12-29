module

public import MolecularGround.Fractional.TrimerNeutralMirrorLine
public import MolecularGround.Fractional.TrimerNeutralResidualProjection

/-! The selected physical ground state determines the low fixed-spin line. -/

open Filter MeasureTheory
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.LocalizedGap

/-- Fix the canonical component with down spin on the last electron. -/
def evenSpinTag : Spins 3 := ![0, 0, 1]

/-- The canonical component of the actual neutral wavefunction in scalar (L^2). -/
def physicalEvenComponent {mol : Molecule} (s : State mol 3) : HeatSpace :=
  (s.hasH1Gradient evenSpinTag).memLp.toLp (s.ψ evenSpinTag)

private theorem canonicalSpin_orbit (σ : Spins 3)
    (hσ : (Finset.univ.filter fun i => σ i = 0).card = 2) :
    ∃ π : Equiv.Perm (Fin 3), σ = evenSpinTag ∘ π := by
  revert σ
  decide +kernel

private theorem canonicalSpin_count :
    (Finset.univ.filter fun σ : Spins 3 =>
      (Finset.univ.filter fun i => σ i = 0).card = 2).card = 3 := by
  decide +kernel

/-- Exactly one third of the total mass is in the canonical fixed-spin component. -/
theorem physicalEvenComponent_norm_sq {D : ℝ} {g : EquilateralTrimer D}
    {s : State g.molecule 3} (hs : g.IsNeutralMember s) :
    ‖physicalEvenComponent s‖ ^ 2 = 1 / 3 := by
  let m := ∫ x, ‖s.ψ evenSpinTag x‖ ^ 2
  have hmass (σ : Spins 3) : (∫ x, ‖s.ψ σ x‖ ^ 2) =
      if (Finset.univ.filter fun i => σ i = 0).card = 2 then m else 0 := by
    split_ifs with hσ
    · obtain ⟨π,rfl⟩ := canonicalSpin_orbit σ hσ
      rw [← (measurePreserving_permute π).integral_comp (by
        rw [← funext (permuteL_apply π)]
        exact (permuteL π).toHomeomorph.measurableEmbedding)]
      apply integral_congr_ae
      filter_upwards [s.antisymmetric π evenSpinTag] with x hx
      rw [hx,norm_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hp|hp <;> simp [hp]
    · calc
        _ = ∫ _ : Config 3, (0 : ℝ) := integral_congr_ae
          ((hs.2.2.2 σ hσ).mono fun x hx => by simp [hx])
        _ = _ := integral_zero _ _
  have hN := hs.1.1
  change (∑ σ, ∫ x, ‖s.ψ σ x‖ ^ 2) = 1 at hN
  simp_rw [hmass] at hN
  rw [← Finset.sum_filter, Finset.sum_const, canonicalSpin_count, nsmul_eq_mul] at hN
  rw [physicalEvenComponent,Lp.norm_toLp,toReal_eLpNorm_sq (s.hasH1Gradient evenSpinTag).memLp]
  change m = 1 / 3
  norm_num at hN
  linarith only [hN]

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)

/-- A selected physical neutral with energy below the cutoff provides the
nonzero vector spanning the exact low fixed-spin line. -/
theorem physicalEvenComponent_line (hD : 384 * G.R ≤ D) {s : State g.molecule 3}
    (hs : g.IsNeutralMember s) (hE : s.energy < G.level) :
    ∃ x : G.block g H, (x : HeatSpace) = physicalEvenComponent s ∧ x ≠ 0 ∧
      MirrorEvenOdd g G H x := by
  let U := physicalEvenComponent s
  let l := fun z => (2 * (g.molecule.coulombEnergy z - s.energy)) • s.ψ evenSpinTag z
  have hu : HasH2Laplacian (s.ψ evenSpinTag) (s.grad evenSpinTag) l :=
    (s.hasH1Gradient evenSpinTag).hasH2Laplacian_of_equation fun _ hη =>
      s.equation hs.1.2.le hs.1.excess_eq_zero evenSpinTag hη
  have he : U =ᵐ[volume] s.ψ evenSpinTag := (s.hasH1Gradient evenSpinTag).memLp.coeFn_toLp
  have hR : (0 : HeatSpace) =ᵐ[volume] g.molecule.shifted s.energy (s.ψ evenSpinTag) l := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Config 3))] with z hz
    rw [hz]
    change (0 : ℂ) = -(1 / 2 : ℝ) • ((2 * (g.molecule.coulombEnergy z - s.energy)) •
      s.ψ evenSpinTag z) + (g.molecule.coulombEnergy z - s.energy) • s.ψ evenSpinTag z
    rw [smul_smul, show -(1 / 2 : ℝ) * (2 * (g.molecule.coulombEnergy z - s.energy)) =
      -(g.molecule.coulombEnergy z - s.energy) by ring, neg_smul, neg_add_cancel]
  obtain ⟨W,_,_,_,_,hLow,_,_,_,_,_,hGap⟩ :=
    G.residual_high g H hD hE hu he hR
  have hW : W = 0 := by
    rw [norm_zero] at hGap
    exact norm_eq_zero.mp ((nonpos_of_mul_nonpos_right hGap (sub_pos.mpr hE)).antisymm (norm_nonneg _))
  rw [hW,sub_zero] at hLow
  refine ⟨⟨U,hLow⟩,rfl,?_,?_⟩
  · intro hz
    have h := physicalEvenComponent_norm_sq hs
    have h' : U = 0 := congrArg Subtype.val hz
    change ‖U‖ ^ 2 = _ at h
    simp [h'] at h
  · constructor
    · apply Lp.ext
      refine ((Motion.mirror g).pull_ae U).trans ?_
      filter_upwards [(Motion.mirror g).mp.quasiMeasurePreserving.ae he, he,
        hs.2.2.1 evenSpinTag] with z h₁ h₂ h₃
      exact h₁.trans (h₃.trans h₂.symm)
    · apply Lp.ext
      refine ((Motion.electrons g.molecule Central.swap).pull_ae U).trans ?_
      have hSpin : evenSpinTag ∘ Central.swap = evenSpinTag := by decide +kernel
      have hSign : Equiv.Perm.sign Central.swap = -1 :=
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)
      filter_upwards [(Motion.electrons g.molecule Central.swap).mp.quasiMeasurePreserving.ae he,
        he, s.antisymmetric Central.swap evenSpinTag, Lp.coeFn_neg U] with z h₁ h₂ h₃ h₄
      change U (permute Central.swap z) = (-U) z
      change U (permute Central.swap z) = s.ψ evenSpinTag (permute Central.swap z) at h₁
      rw [h₁,h₄,Pi.neg_apply,h₂]
      rw [hSpin,hSign] at h₃
      norm_num at h₃
      exact h₃


/-- The checked standard-mode trial supplies the cutoff separation required by
the fixed-spin ground-state connection. -/
theorem physicalEvenComponent_line_of_labels (hD : 384 * G.R ≤ D)
    (P : G.BlockLabels g H hD) {s : State g.molecule 3}
    (hs : g.IsNeutralMember s) :
    ∃ x : G.block g H, (x : HeatSpace) = physicalEvenComponent s ∧ x ≠ 0 ∧
      MirrorEvenOdd g G H x := by
  obtain ⟨w,dw,hw,ho,hn,he⟩ := P.odd_trial
  have hupper : groundEnergy g.molecule 3 ≤
      (G.energy g H hD (some (some 0)) : EReal) := by
    exact g.ground_le_of_odd_trial (B := G.energy g H hD (some (some 0))) hw ho
      (by rw [hn]; exact zero_lt_one) (by rw [he,hn,mul_one])
  have h₁ : s.energy ≤ G.energy g H hD (some (some 0)) :=
    EReal.coe_le_coe_iff.mp (hs.1.2.trans_le hupper)
  obtain ⟨Q,_,hQ⟩ := P.modes
  have h₂ := Q.below (some (some 0))
  rw [hQ] at h₂
  exact G.physicalEvenComponent_line g H hD hs (h₁.trans_lt h₂)

end MolecularGround.Fractional.Trimer.LocalizedGap
