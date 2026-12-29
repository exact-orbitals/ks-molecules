module

public import MolecularGround.Fractional.TrimerIonSimpleBarrier
public import MolecularGround.Fractional.TrimerScalarWeak
import all MolecularGround.Fractional.TrimerOverlapMaximum

/-! Single-scale exterior comparison for the two-electron bridge carrier. -/

open MeasureTheory Set Topology Real
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem ionBridgeCompare {D I M : ℝ} (hD : 128 ≤ D) (hI : 1/2 ≤ I)
    (hM : 0 ≤ M) (g : EquilateralTrimer D) {ρ : R3 → ℝ}
    (hc : Continuous ρ) (hs : ContDiffOn ℝ ∞ ρ (range g.molecule.position)ᶜ)
    (hDecay : ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → √(ρ x) < ε)
    (hBoundary : ∀ x, siteDistance g x = 8 → √(ρ x) ≤ M)
    (hw : ∀ η : R3 → ℝ, IsTest η → tsupport η ⊆ {y | 0 < siteDistance g y} →
      (∀ x, 0 ≤ η x) →
      (∫ y, 2 * (I - ∑ i, 1 / ‖y - g.position i‖) * √(ρ y) * η y) ≤
        ∫ y, Δ η y * √(ρ y)) :
    ∀ x, 8 ≤ siteDistance g x → √(ρ x) ≤ (M * exp 8) * ionBridgeWeight g x := by
  have hD0 : 0 < D := by linarith
  let c := M * exp 8
  let u := fun y => √(ρ y)
  let b := fun y => c * ionBridgeWeight g y
  let V := fun y : R3 => I - ∑ i, 1 / ‖y - g.position i‖
  let Ω := {y | 0 < siteDistance g y}
  let K := {y | 8 ≤ siteDistance g y}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (siteDistance_continuous g)
  have hK : IsClosed K := isClosed_le continuous_const (siteDistance_continuous g)
  have hu : Continuous u := continuous_sqrt.comp hc
  have hb : Continuous b := by unfold b ionBridgeWeight; fun_prop
  have hb0 (y : R3) (_hy : y ∈ K) : 0 ≤ b y := by
    unfold b c ionBridgeWeight
    positivity
  have hV : ContinuousOn V Ω := by
    apply continuousOn_const.sub
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.div
      (continuous_id.sub continuous_const).norm.continuousOn fun y hy => ?_
    exact (lt_of_lt_of_le hy (siteDistance_le g y i)).ne'
  have hB (y : R3) (hy : siteDistance g y = 8) : u y ≤ b y := by
    obtain ⟨i,hi⟩ := siteDistance_eq g y
    have he : exp (-8) ≤ ionBridgeWeight g y := by
      refine (exp_le_exp.mpr ?_).trans (Finset.single_le_sum
        (f := fun j => exp (-(1 - 32/D) * ‖y - g.position j‖))
        (fun j _ => (exp_pos _).le) (Finset.mem_univ i))
      rw [hi,hy]
      linarith [show 0 ≤ 32/D by positivity]
    exact (hBoundary y hy).trans ((show M = c * exp (-8) by
      dsimp [c]
      rw [mul_assoc, ← exp_add]
      norm_num).le.trans (mul_le_mul_of_nonneg_left he (by dsimp [c]; positivity)))
  intro x hx
  by_contra! h
  obtain ⟨y,hy,hPos,hMax⟩ := positive_global_max hK hu hb.continuousOn hb0 hDecay hx (sub_pos.mpr h)
  have hy' : 8 < siteDistance g y := lt_of_le_of_ne hy fun he =>
    not_le_of_gt (sub_pos.mp hPos) (hB y he.symm)
  have hyΩ : y ∈ Ω := by change 0 < siteDistance g y; linarith
  have hCM : 0 < u y := (hb0 y hy).trans_lt (sub_pos.mp hPos)
  obtain ⟨hu₂,hLap⟩ := weak_to_positive_laplacian g hΩ hc hs
    (fun _ hy => hy) hV hw y hyΩ hCM
  have hDist (i : Fin 3) : 8 ≤ ‖y - g.position i‖ := hy.trans (siteDistance_le g y i)
  have hVpos : 0 < V y := by
    have hsum : (∑ i, 1 / ‖y - g.position i‖) ≤ ∑ _i : Fin 3, (1:ℝ)/8 :=
      Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le (by norm_num) (hDist i)
    norm_num at hsum
    dsimp [V]
    simp only [one_div]
    linarith only [hI, hsum]
  have hBSmooth : ContDiffAt ℝ 2 (ionBridgeWeight g) y := by
    unfold ionBridgeWeight
    refine ContDiffAt.sum fun i _ => ?_
    have hh : y - g.position i ≠ 0 :=
      norm_ne_zero_iff.mp ((by norm_num : (0:ℝ)<8).trans_le (hDist i)).ne'
    exact (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm ℝ hh)).exp
  have hb₂ : ContDiffAt ℝ 2 b y := by change ContDiffAt ℝ 2 (c • ionBridgeWeight g) y; exact hBSmooth.const_smul c
  have hbLap : Δ b y ≤ 2 * V y * b y := by
    have hOp := ionBridgeWeight_operator hD hI y hy
    have hmul := mul_le_mul_of_nonneg_left hOp (show 0 ≤ c by dsimp [c]; positivity)
    rw [show b = c • ionBridgeWeight g by rfl, InnerProductSpace.laplacian_smul c hBSmooth]
    simp only [Pi.smul_apply, smul_eq_mul]
    change c * Δ (ionBridgeWeight g) y ≤ 2 * V y * (c * ionBridgeWeight g y)
    dsimp [V]
    nlinarith only [hmul]
  exact no_scalar_positive_max hu₂ hb₂ hLap hbLap hVpos (sub_pos.mp hPos)
    (hMax.isLocalMax ((siteDistance_continuous g).continuousAt.preimage_mem_nhds (Ici_mem_nhds hy')))

end MolecularGround.Fractional.ReciprocalCrossing
