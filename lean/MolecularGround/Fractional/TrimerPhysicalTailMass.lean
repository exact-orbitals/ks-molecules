module

public import MolecularGround.Fractional.TrimerUniformIonTail
public import MolecularGround.Fractional.TrimerPhysicalMixture

/-! Exponential regional mass control of both fixed ground members. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open ReciprocalCrossing

variable {D t : ℝ} {g : EquilateralTrimer D}

/-- A far region defined without any origin restriction on the trimer. -/
def farRegion (g : EquilateralTrimer D) :=
  {y : R3 | 1 + |ionThresholdRadius g.molecule (1/16)| + 8*D ≤ ‖y‖}

lemma farRegion_measurable (g : EquilateralTrimer D) : MeasurableSet (farRegion g) :=
  measurableSet_le measurable_const measurable_norm

private lemma tail_bound {n : ℕ} (s : State g.molecule (n+1)) (hs : s.IsGround)
    (hD : 0 ≤ D) (hg : ((s.energy+1/4:ℝ) : EReal) ≤ groundEnergy g.molecule n) :
    s.electronsIn (farRegion g) ≤ (Fintype.card (Spins (n+1)) : ℝ) *
      ((n+1:ℝ) * (Real.exp (-2*D) * (192*(n+1:ℝ)))) := by
  let R := ionThresholdRadius g.molecule (1/16)
  let b := Real.sqrt (1/48)
  have hb : 1/8 ≤ b := by unfold b; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hA := farRegion_measurable g
  have hh (σ : Spins (n+1)) (j : Fin (n+1)) :
      (∫ x, (farRegion g).indicator (fun _ => (1:ℝ)) (pos x j) * ‖s.ψ σ x‖ ^ 2) ≤
        Real.exp (-2*D) * (192*(n+1:ℝ)) := by
    let v := fun x => Real.exp (b * (powerAt j (1/2) x - (1+|R|))) • s.ψ σ x
    obtain ⟨hf,hF⟩ := state_displacedTail_of_gap s hs (δ := 1/4) (by norm_num) hg j σ
    have hv : MemLp v 2 volume := by
      simpa only [v,b,R,show (1/4:ℝ)/12 = 1/48 by norm_num,show (1/4:ℝ)/4 = 1/16 by norm_num] using hf
    have hV : (∫ x, ‖v x‖ ^ 2) ≤ 192*(n+1:ℝ) := by
      convert hF using 1
      · norm_num [v,b,R]
      · simp only [EquilateralTrimer.molecule]
        norm_num [Finset.sum_const]
        left; change 192 = 8 * (((Finset.univ : Finset (Fin 3)).card : ℝ) * 8)
        rw [show (Finset.univ : Finset (Fin 3)).card = 3 by decide];ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le)
    rw [← integral_const_mul]
    refine integral_mono (s.integrable_electronsIn hA σ j)
      ((hv.integrable_norm_pow two_ne_zero).const_mul _) fun x => ?_
    by_cases hx : pos x j ∈ farRegion g
    · rw [Set.indicator_of_mem hx]
      change 1 + |R| + 8*D ≤ ‖pos x j‖ at hx
      have hle : D ≤ b * (powerAt j (1/2) x - (1+|R|)) := by
        have h₀ : 8 * D ≤ powerAt j (1/2) x - (1+|R|) := by linarith [norm_pos_le_half x j]
        nlinarith [mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ powerAt j (1/2) x - (1+|R|))]
      dsimp only [v]
      rw [norm_smul,Real.norm_eq_abs,Real.abs_exp,mul_pow,← mul_assoc,sq (Real.exp _),
        ← Real.exp_add,← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr (by linarith)) (sq_nonneg _)
    rw [Set.indicator_of_notMem hx,zero_mul]
    positivity
  unfold State.electronsIn
  simp_rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ : Spins (n+1), ∑ _ : Fin (n+1), Real.exp (-2*D) * (192*(n+1:ℝ)) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [integral_finsetSum _ fun j _ => s.integrable_electronsIn hA σ j]
      exact Finset.sum_le_sum fun j _ => hh σ j
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem PhysicalPair.eventually_tail_mass :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (P : PhysicalPair g)
      (t : ℝ), 0 ≤ t → t ≤ 1 →
      (∫ x in farRegion g, P.density t x) ≤ 14000 * Real.exp (-2*D) := by
  obtain ⟨_,_,D₀,_,he⟩ := energyBounds_for_ground
  filter_upwards [eventually_ge_atTop D₀,eventually_ge_atTop (16:ℝ)] with D hD hd g P t ht ht'
  have h := he D hD g _ _ P.hn.1 P.hi.1
  have hd₀ : 0 ≤ D := by linarith
  have hd' : D⁻¹ ≤ 1/16 := by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) hd
  have h₃ : ((P.neutral.energy+1/4:ℝ) : EReal) ≤ groundEnergy g.molecule 2 := by
    rw [← P.hi.1.2,EReal.coe_le_coe_iff]
    linarith [h.error_small,(abs_le.mp h.three).2,(abs_le.mp h.two).1]
  have h₂ : ((P.ion.energy+1/4:ℝ) : EReal) ≤ groundEnergy g.molecule 1 := by
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) h.one
    linarith [h.error_small,(abs_le.mp h.two).2,h.error_nonneg]
  have hn := tail_bound P.neutral P.hn.1 hd₀ h₃
  have hi := tail_bound P.ion P.hi.1 hd₀ h₂
  rw [P.region t (farRegion_measurable g)]
  rw [show Fintype.card (Spins (2+1)) = 8 by decide] at hn
  rw [show Fintype.card (Spins (1+1)) = 4 by decide] at hi
  norm_num at hn hi
  rw [neg_mul]
  linarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left hi ht,
    mul_nonneg ht (Real.exp_pos (-(2*D))).le,Real.exp_pos (-(2*D))]

end MolecularGround.Fractional.Trimer
