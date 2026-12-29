module

public import MolecularGround.Analysis.PositiveSolutions

/-! A local form of the provider's positive-solution kernel argument.
Only the test equation on the larger ball is used. -/

open MeasureTheory Filter Topology Metric
open scoped ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- A nonnegative supersolution on a sixfold ball with positive mass
on the inner ball has a positive essential lower bound there. -/
theorem exists_pos_le_of_local_supersolution {g : R3 → ℝ}
    (hg : LocallyIntegrable g volume) (hg0 : ∀ᵐ x, 0 ≤ g x)
    {a : R3} {S C : ℝ} (hS : 0 < S) (hI : 0 < ∫ x in ball a S, g x)
    (hC : ∀ η : R3 → ℝ, IsTest η → (∀ x, 0 ≤ η x) → tsupport η ⊆ ball a (6 * S) →
      ∫ x, Δ η x * g x ≤ C * ∫ x, η x * g x) :
    ∃ m > 0, ∀ᵐ x, x ∈ ball a S → m ≤ g x := by
  obtain ⟨τ, hτ, M, hM, hpole⟩ := exists_le_laplacian_pole (ι := Fin 3) (by simp)
    (by linarith : 0 < 4 * S) (C + 1)
  obtain ⟨Λ, hΛ, hker⟩ := exists_integral_pointKernel_le
  set κ : ℝ := (3 * S)⁻¹ * expNegInvGlue (S / τ) with hκ
  have hκ0 : 0 < κ := mul_pos (by positivity) (expNegInvGlue.pos_of_pos (by positivity))
  set I : ℝ := ∫ x in ball a S, g x
  refine ⟨κ * I / (M * Λ + 1), by positivity, ?_⟩
  filter_upwards [ae_tendsto_integral_kernel hg (4 * S), hg0] with c hc hgc hcR
  obtain ⟨hc1, hc2⟩ := hc
  -- the test functions
  have ht : ∀ ε, 0 < ε → IsTest (pole c (4 * S) τ ε) := fun ε hε => isTest_pole hτ hε
  have hsupp : ∀ ε, tsupport (pole c (4 * S) τ ε) ⊆ ball a (6 * S) := fun ε => by
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall :
      tsupport (pole c (4 * S) τ ε) ⊆ closedBall c (4 * S)).trans fun x hx => ?_
    · rw [mem_closedBall_iff_norm]
      by_contra! h1
      exact hx (pole_eq_zero hτ h1.le)
    · have ht := dist_triangle x c a
      rw [mem_closedBall] at hx
      have hca : dist c a < S := hcR
      change dist x a < 6 * S
      linarith
  have hlow : ∀ x ∈ ball a S, κ ≤ pole c (4 * S) τ S x := fun x hx => by
    have ht := dist_triangle x a c
    rw [dist_comm a c, dist_eq_norm x c] at ht
    have hx' : dist x a < S := hx
    have hc' : dist c a < S := hcR
    have h1 : ‖x - c‖ < 2 * S := by linarith
    have h2 : √(S ^ 2 + ‖x - c‖ ^ 2) ≤ 3 * S := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith [norm_nonneg (x - c)]
    refine mul_le_mul (inv_anti₀ (by positivity) h2) (expNegInvGlue.monotone ?_)
      (expNegInvGlue.nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hτ.le
  -- the estimate for one test function
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), κ * I ≤ M * ((∫ x, pointKernel c ε x *
      (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x) + g c * Λ) := by
    filter_upwards [hc1, Ioc_mem_nhdsGT hS] with ε hi hε
    obtain ⟨hk1, hk2⟩ := hker c ε hε.1
    have i1 := (ht ε hε.1).integrable_mul hg
    have i2 := (ht ε hε.1).laplacian.integrable_mul hg
    have h1 := hC _ (ht ε hε.1) pole_nonneg (hsupp ε)
    have h2 : κ * I ≤ ∫ x, pole c (4 * S) τ ε x * g x := by
      rw [← integral_const_mul]
      refine le_trans (integral_mono_ae ?_ i1.integrableOn ?_) (setIntegral_le_integral i1
        (hg0.mono fun x hx => mul_nonneg (pole_nonneg x) hx))
      · exact ((hg.integrableOn_isCompact (isCompact_closedBall a S)).mono_set
          ball_subset_closedBall).const_mul κ
      · filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hg0] with x hx hx0
        exact mul_le_mul_of_nonneg_right ((hlow x hx).trans (pole_anti hτ hε.1 hε.2 x)) hx0
    have i3 := hi.add (hk1.const_mul (g c))
    have h3 : ∫ x, pole c (4 * S) τ ε x * g x ≤ ∫ x, ((Δ (pole c (4 * S) τ ε) x * g x -
        C * (pole c (4 * S) τ ε x * g x)) + M * (pointKernel c ε x *
          (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x + g c * pointKernel c ε x)) := by
      refine integral_mono_ae i1 ((i2.sub (i1.const_mul C)).add (i3.const_mul M)) ?_
      filter_upwards [hg0, Measure.ae_ne volume c] with x hx hxc
      have h4 := mul_le_mul_of_nonneg_right (hpole c ε hε.1 x hxc) hx
      have h5 : (if ‖x - c‖ < 4 * S then ε ^ 2 / (‖x - c‖ * (‖x - c‖ ^ 2 + ε ^ 2) ^ 2) else 0) *
          g x ≤ pointKernel c ε x * (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x +
            g c * pointKernel c ε x := by
        have h6 := pointKernel_nonneg c ε x
        by_cases h7 : ‖x - c‖ < 4 * S
        · rw [ite_eq_left h7, Set.indicator_of_mem (mem_ball_iff_norm.2 h7)]
          have h8 : g x ≤ ‖g x - g c‖ + g c := by
            rw [Real.norm_eq_abs]
            linarith [le_abs_self (g x - g c)]
          calc _ ≤ pointKernel c ε x * (‖g x - g c‖ + g c) := mul_le_mul_of_nonneg_left h8 h6
            _ = _ := by ring
        · rw [ite_eq_right h7, zero_mul]
          exact add_nonneg (mul_nonneg h6 (Set.indicator_nonneg (fun _ _ => norm_nonneg _) x))
            (mul_nonneg hgc h6)
      have h6 := mul_le_mul_of_nonneg_left h5 hM
      linarith
    have h4 : ∫ x, ((Δ (pole c (4 * S) τ ε) x * g x - C * (pole c (4 * S) τ ε x * g x)) +
        M * (pointKernel c ε x * (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x +
          g c * pointKernel c ε x)) = ((∫ x, Δ (pole c (4 * S) τ ε) x * g x) -
        C * ∫ x, pole c (4 * S) τ ε x * g x) + M * ((∫ x, pointKernel c ε x *
          (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x) +
            g c * ∫ x, pointKernel c ε x) := by
      have i4 : Integrable fun x => Δ (pole c (4 * S) τ ε) x * g x -
        C * (pole c (4 * S) τ ε x * g x) := i2.sub (i1.const_mul C)
      have i5 : Integrable fun x => M * (pointKernel c ε x *
        (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x + g c * pointKernel c ε x) :=
        i3.const_mul M
      rw [integral_add i4 i5, integral_sub i2 (i1.const_mul C), integral_const_mul,
        integral_const_mul, integral_add hi (hk1.const_mul (g c)), integral_const_mul]
    have h5 := mul_le_mul_of_nonneg_left hk2 hgc
    have h6 := mul_le_mul_of_nonneg_left h5 hM
    linarith
  have h1 : Tendsto (fun ε => M * ((∫ x, pointKernel c ε x *
      (ball c (4 * S)).indicator (fun x => ‖g x - g c‖) x) + g c * Λ)) (𝓝[>] 0)
      (𝓝 (M * (0 + g c * Λ))) := (hc2.add_const _).const_mul M
  have h2 := ge_of_tendsto h1 key
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The local essential lower bound propagates from a positive-mass ball
through a connected open region without using data outside the region. -/
theorem locally_pos_of_connected_supersolution {g : R3 → ℝ} {Ω : Set R3}
    (hg : LocallyIntegrable g volume) (hg0 : ∀ᵐ x, 0 ≤ g x)
    (hΩ : IsOpen Ω) (hConn : IsPreconnected Ω)
    (hEq : ∀ (a : R3) (S : ℝ), 0 < S → ball a (6 * S) ⊆ Ω → ∃ C : ℝ,
      ∀ η : R3 → ℝ, IsTest η → (∀ x, 0 ≤ η x) → tsupport η ⊆ ball a (6 * S) →
        ∫ x, Δ η x * g x ≤ C * ∫ x, η x * g x)
    (hSeed : ∃ a ∈ Ω, ∃ S > 0, ball a (6 * S) ⊆ Ω ∧ 0 < ∫ x in ball a S, g x) :
    ∀ a ∈ Ω, ∃ S > 0, ∃ m > 0, ∀ᵐ x, x ∈ ball a S → m ≤ g x := by
  let P : Set R3 := {a | ∃ S > 0, ∃ m > 0, ∀ᵐ x, x ∈ ball a S → m ≤ g x}
  have hPopen : IsOpen P := by
    refine isOpen_iff.2 fun a ha => ?_
    obtain ⟨S, hS, m, hm, he⟩ := ha
    refine ⟨S / 2, by positivity, fun y hy => ?_⟩
    have hy' : dist y a < S / 2 := hy
    refine ⟨S / 2, by positivity, m, hm, he.mono fun x hx hxy => hx ?_⟩
    have ht := dist_triangle x y a
    have hxy' : dist x y < S / 2 := hxy
    change dist x a < S
    linarith
  have hStart : (Ω ∩ P).Nonempty := by
    obtain ⟨a, ha, S, hS, hSub, hMass⟩ := hSeed
    obtain ⟨C, hC⟩ := hEq a S hS hSub
    obtain ⟨m, hm, he⟩ := exists_pos_le_of_local_supersolution hg hg0 hS hMass hC
    exact ⟨a, ha, S, hS, m, hm, he⟩
  have hClosed : closure P ∩ Ω ⊆ P := by
    intro a ha
    obtain ⟨R, hR, hSub⟩ := isOpen_iff.1 hΩ a ha.2
    let S := R / 6
    have hS : 0 < S := by positivity
    have hSub' : ball a (6 * S) ⊆ Ω := by
      rw [show 6 * S = R by dsimp [S]; ring]
      exact hSub
    obtain ⟨y, hy, hyD⟩ := mem_closure_iff.1 ha.1 (S / 2) (by positivity)
    obtain ⟨δ, hδ, m, hm, hLower⟩ := hy
    let δ' := min δ (S / 2)
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    have hsmall : ball y δ' ⊆ ball a S := by
      intro x hx
      have hx' : dist x y < δ' := hx
      have hh := dist_triangle x y a
      rw [dist_comm y a] at hh
      change dist x a < S
      linarith [min_le_right δ (S / 2)]
    have hI : IntegrableOn g (ball a S) := (hg.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hIs : IntegrableOn g (ball y δ') := hI.mono_set hsmall
    have hms : (∫ _x in ball y δ', m) ≤ ∫ x in ball y δ', g x := by
      refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hIs ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hLower] with x hx hx'
      exact hx' (ball_subset_ball (min_le_left δ (S / 2)) hx)
    have hmass : 0 < (∫ x in ball a S, g x) := by
      have hpos : 0 < (∫ _x in ball y δ', m) := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_pos (ENNReal.toReal_pos (measure_ball_pos volume y hδ').ne' measure_ball_lt_top.ne) hm
      exact hpos.trans_le (hms.trans (setIntegral_mono_set hI (ae_restrict_of_ae hg0)
        (ae_of_all _ hsmall)))
    obtain ⟨C, hC⟩ := hEq a S hS hSub'
    obtain ⟨M, hM, he⟩ := exists_pos_le_of_local_supersolution hg hg0 hS hmass hC
    exact ⟨S, hS, M, hM, he⟩
  exact hConn.subset_of_closure_inter_subset hPopen hStart hClosed

/-- Nontriviality of a nonnegative function on an open region supplies a
positive-mass seed ball whose sixfold enlargement stays in the region. -/
theorem exists_positive_mass_seed {g : R3 → ℝ} {Ω : Set R3}
    (hg : LocallyIntegrable g volume) (hg0 : ∀ᵐ x, 0 ≤ g x) (hΩ : IsOpen Ω)
    (hNe : ¬ ∀ᵐ x, x ∈ Ω → g x = 0) :
    ∃ a ∈ Ω, ∃ S > 0, ball a (6 * S) ⊆ Ω ∧ 0 < ∫ x in ball a S, g x := by
  classical
  have hR (a : Ω) : ∃ S > 0, ball (a : R3) (6 * S) ⊆ Ω := by
    obtain ⟨R, hRp, hSub⟩ := isOpen_iff.1 hΩ a a.2
    refine ⟨R / 6, by positivity, ?_⟩
    rw [show 6 * (R / 6) = R by ring]
    exact hSub
  choose r hr hSub using hR
  have hCover : Ω ⊆ ⋃ a : Ω, ball (a : R3) (r a) := fun a ha =>
    Set.mem_iUnion.2 ⟨⟨a, ha⟩, mem_ball_self (hr ⟨a, ha⟩)⟩
  obtain ⟨J, hJ, hCover'⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
    (fun a : Ω => ball (a : R3) (r a)) (fun _ => isOpen_ball) hCover
  by_contra! hMass
  let _ : Countable J := hJ.to_subtype
  have hZero (a : J) : ∀ᵐ x, x ∈ ball (a.1 : R3) (r a.1) → g x = 0 := by
    have hi := (hg.integrableOn_isCompact (isCompact_closedBall (a.1 : R3) (r a.1))).mono_set
      ball_subset_closedBall
    have hp : 0 ≤ ∫ x in ball (a.1 : R3) (r a.1), g x := integral_nonneg_of_ae (ae_restrict_of_ae hg0)
    have hzero := le_antisymm (hMass a.1 a.1.2 (r a.1) (hr a.1) (hSub a.1)) hp
    apply (ae_restrict_iff' measurableSet_ball).1
    exact (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hg0) hi).mp hzero
  apply hNe
  filter_upwards [ae_all_iff.2 hZero] with x hx hxΩ
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hCover' hxΩ)
  obtain ⟨haJ, haB⟩ := Set.mem_iUnion.1 ha
  exact hx ⟨a, haJ⟩ haB

end MolecularGround.Fractional
