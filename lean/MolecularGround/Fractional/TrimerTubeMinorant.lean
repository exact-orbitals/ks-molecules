module

public import MolecularGround.Fractional.TrimerTubeEndpoint
public import MolecularGround.Fractional.TrimerTransposition

/-! A Coulomb heat transfer minorant from collision-free moving tubes. -/

open MeasureTheory Filter Topology TopologicalSpace
open scoped InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Tube

def Positive (u : HeatSpace) := ∀ᵐ x, 0 ≤ (u x).re

variable {mol : Molecule} (H : HeatResolvent mol) (E T : ℝ)

lemma minorant_of_positive (q q' : HeatSpace) (β : ℝ)
    (h : ∀ u : HeatSpace, Positive u → Positive (remainderWave (H.evolution E T) q q' β u)) :
    TransferMinorant (H.evolution E T) q q' β := by
  let A := remainderWave (H.evolution E T) q q' β
  intro u
  let v := modulus u
  have hw (a : ℂ) : ∀ᵐ x, (a * A u x).re ≤ ‖a‖ * (A v x).re := by
    have hp : Positive ((‖a‖ : ℂ) • v - a • u) := by
      filter_upwards [Lp.coeFn_sub ((‖a‖ : ℂ) • v) (a • u),
        Lp.coeFn_smul (‖a‖ : ℂ) v,Lp.coeFn_smul a u,modulus_ae u] with x hx hy hz hv
      rw [hx,Pi.sub_apply,hy,hz,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        show v x = _ from hv,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re]
      exact sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (norm_mul _ _))
    have he (a b : ℂ) : A (a • v - b • u) = a • A v - b • A u := by
      unfold A remainderWave HeatResolvent.evolution
      simp only [map_sub,map_smul,inner_sub_right,inner_smul_right,smul_sub,
        smul_comm (Real.exp _) a,smul_comm (Real.exp _) b]
      module
    have hh : Positive (A ((‖a‖ : ℂ) • v - a • u)) := h _ hp
    rw [he] at hh
    filter_upwards [hh,Lp.coeFn_sub ((‖a‖ : ℂ) • A v) (a • A u),
      Lp.coeFn_smul (‖a‖ : ℂ) (A v),Lp.coeFn_smul a (A u)] with x hx hy hz hv
    rw [hy,Pi.sub_apply,hz,hv,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      Complex.sub_re,Complex.re_ofReal_mul] at hx
    exact sub_nonneg.mp hx
  filter_upwards [ae_all_iff.mpr (fun n => hw (denseSeq ℂ n))] with x hx
  have hclosed : IsClosed {a : ℂ | (a * A u x).re ≤ ‖a‖ * (A v x).re} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hall (a : ℂ) : (a * A u x).re ≤ ‖a‖ * (A v x).re :=
    closure_minimal (Set.range_subset_iff.mpr hx) hclosed ((denseRange_denseSeq ℂ) a)
  change ‖A u x‖ ≤ (A v x).re
  by_cases hz : A u x = 0
  · simpa only [hz,norm_zero,mul_zero,Complex.zero_re,norm_one,one_mul] using hall 1
  have h₁ := hall (conj (A u x))
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    Complex.norm_conj,sq] at h₁
  exact le_of_mul_le_mul_left h₁ (norm_pos_iff.mpr hz)

def TransferPaths (D : ℝ) (q q' : HeatSpace) :=
  ∀ᵐ x, q' x ≠ 0 → ∃ R, ∃ P : Path x R (4/5*D), Smooth P ∧
    ∀ᵐ y, q y ≠ 0 → ‖y-P.center (4/5*D)‖ ≤ R/2 ∧ ‖y-x‖^2 ≤ 401/200*D^2

def BoundedProbe (q : HeatSpace) :=
  ∀ᵐ y, q y = ((q y).re : ℂ) ∧ 0 ≤ (q y).re ∧ (q y).re ≤ 1

def PreservesPositive : Prop := ∀ u : HeatSpace, Positive u →
  ∀ s : ℝ, 0 < s → Positive (H.evolution E s u)

lemma pair_real {q u : HeatSpace} (hq : BoundedProbe q) :
    (⟪q,u⟫_ℂ).re = ∫ y, (q y).re * (u y).re := by
  rw [HeatResolvent.re_pair (F := q) (U := u) .rfl .rfl]
  apply integral_congr_ae
  filter_upwards [hq] with y hy
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply,hy.1]
  simp [mul_comm]

def rate (D : ℝ) := Real.exp (-247/100*D) / mass

lemma rate_pos (D : ℝ) : 0 < rate D := div_pos (Real.exp_pos _) mass_pos

theorem eventually_minorant :
    ∀ᶠ D : ℝ in atTop, ∀ {mol : Molecule} (H : HeatResolvent mol) (E : ℝ),
      -301/200 ≤ E → PreservesPositive H E → ∀ q q', BoundedProbe q → BoundedProbe q' →
      TransferPaths D q q' → TransferMinorant (H.evolution E (4/5*D)) q q' (rate D) := by
  filter_upwards [eventually_terminal,eventually_gt_atTop (0:ℝ)] with D hd hD mol H E hE hp
    q q' hq hq' hpaths
  apply minorant_of_positive
  intro u hu
  have ht : 0 < 4/5*D := by positivity
  have hn := from_point H hE ht (f := u) (fun s hs => hp u hu s hs.1)
  have hzero := hp u hu _ ht
  let b := (rate D : ℂ) * ⟪q,u⟫_ℂ
  filter_upwards [hn,hzero,hpaths,hq',Lp.coeFn_sub (H.evolution E (4/5*D) u) (b • q'),
    Lp.coeFn_smul b q'] with x hx hx' hpath hqx h1 h2
  unfold remainderWave
  rw [h1,Pi.sub_apply,h2,Pi.smul_apply,smul_eq_mul,Complex.sub_re]
  by_cases hz : q' x = 0
  · simpa only [hz,mul_zero,Complex.zero_re,sub_zero] using hx'
  obtain ⟨R,P,hs,htarget⟩ := hpath hz
  have hlow : Real.exp (-247/100*D) * (⟪q,u⟫_ℂ).re ≤ (⟪P.test (4/5*D),u⟫_ℂ).re := by
    rw [pair_real hq,test_pair,← integral_const_mul]
    have hφ := wave_test x (4/5*D) (show 0 < R by linarith [P.radius]) P.center
    have hgi := L2Limit.integrable_smul hφ.memLp
      (show MemLp (fun y => (u y).re) 2 volume from Complex.reCLM.comp_memLp' (Lp.memLp u))
    refine integral_mono_of_nonneg ?_ hgi ?_
    · filter_upwards [hu,hq] with y hy hy'
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hy'.2.1 hy)
    · filter_upwards [hu,hq,htarget] with y hy hq₁ htar
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hy
      by_cases hy' : q y = 0
      · rw [hy',Complex.zero_re,mul_zero]
        exact mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hq₁.2.2).trans
        (hd _ _ _ P (htar hy').1 (htar hy').2)
  have h3 : b.re ≤ (H.evolution E (4/5*D) u x).re := by
    unfold b rate
    rw [Complex.re_ofReal_mul,div_mul_eq_mul_div,div_le_iff₀ mass_pos,mul_comm _ mass]
    exact hlow.trans (hx R P hs)
  rw [hqx.1,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right h3 hqx.2.1).trans
    (mul_le_of_le_one_right hx' hqx.2.2))

end MolecularGround.Fractional.Trimer.Tube
