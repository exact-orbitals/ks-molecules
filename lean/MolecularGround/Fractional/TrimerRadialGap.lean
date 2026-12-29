module

public import MolecularGround.Fractional.TrimerLocalizedGap

/-! The localized gap with radial products for site equivariance. -/

open MeasureTheory
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

theorem compact_radial_trials :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∃ f : R3 → ℝ,
      (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ IsTest f ∧
      (∀ x, R ≤ ‖x‖ → f x = 0) ∧ (∫ x, f x ^ 2) = 1 ∧
      potentialForm (atomicPotential 0) f ≤ -1/2 + K/R^2 := by
  let β₀ : ContDiffBump (0 : ℝ) := ⟨1/4,1,by norm_num,by norm_num⟩
  let β := fun x : R3 => β₀ (‖x‖^2)
  have hβ : ContDiff ℝ ∞ β := β₀.contDiff.comp (by
    simpa using contDiff_normSq_sub (ℓ := ContinuousLinearMap.id ℝ R3) (c := 0))
  have hzero (x : R3) (hx : 1 ≤ ‖x‖) : β x = 0 := by
    apply β₀.zero_of_le_dist
    rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
    change (1:ℝ) ≤ _
    nlinarith
  have hcomp : HasCompactSupport β := .intro (isCompact_closedBall 0 1) fun x hx =>
    hzero x (by rw [Metric.mem_closedBall,dist_zero_right] at hx; exact le_of_not_ge hx)
  obtain ⟨B,hB⟩ := (HasCompactSupport.intro (f := fun x => ∑ i, partialDeriv i β x^2)
    hcomp.isCompact fun x hx => by simp [partialDeriv_eq_zero_of_notMem_tsupport hx]).exists_bound_of_continuous
    (continuous_finsetSum _ fun i _ => (contDiff_partialDeriv hβ i).continuous.pow 2)
  have hp : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨4*B + 1/2,by positivity,fun R hR => ?_⟩
  let χ := fun x : R3 => β (R⁻¹ • x)
  have hc (x : R3) (hx : R ≤ ‖x‖) : χ x = 0 := hzero _ (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hR]
    simpa)
  have ho (x : R3) (hx : ‖x‖ ≤ R/2) : χ x = 1 := by
    apply β₀.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
    change _ ≤ (1/4:ℝ)
    have h1 : ‖R⁻¹ • x‖ ≤ 1/2 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hR]
      linarith
    nlinarith [norm_nonneg (R⁻¹ • x)]
  have ht : IsTest χ := ⟨hβ.comp (by fun_prop),
    .intro (isCompact_closedBall 0 R) fun x hx => hc x (by
      rw [Metric.mem_closedBall,dist_zero_right] at hx; exact le_of_not_ge hx)⟩
  have hgrad (x) : ∑ i, partialDeriv i χ x ^ 2 ≤ R⁻¹ ^ 2 * B := by
    simp only [χ,partialDeriv_comp_smul,smul_eq_mul,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB _)) (sq_nonneg _)
  let u (x : R3) := χ x * profile (R⁻¹ ^ 2) x
  have hu : IsTest u :=
    ⟨ht.smooth.mul (profile_smooth (by positivity)),ht.compact.mul_right⟩
  let m := ∫ x, u x ^ 2
  have hm : 0 < m :=
    (hu.smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      (hu.compact.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
      (fun _ => sq_nonneg _) (by simp [u,ho 0 (by simp; positivity),profile,Real.exp_ne_zero])
  let a := (Real.sqrt m)⁻¹
  have ha2 : a^2 * m = 1 := by
    rw [show a^2 = m⁻¹ by unfold a; rw [inv_pow,Real.sq_sqrt hm.le],inv_mul_cancel₀ hm.ne']
  refine ⟨fun x => a * u x, (by intro x y hxy; simp [u,χ,β,norm_smul,profile,hxy]), ⟨contDiff_const.mul hu.smooth,hu.compact.mul_left⟩,
    fun x hx => by simp [u,hc x hx], ?_, ?_⟩
  · simp only [mul_pow,integral_const_mul]
    exact ha2
  rw [form_const hu]
  have h := trial_energy (μ := R⁻¹ ^ 2) (f := u) (by positivity) ht (by positivity)
    hgrad ho hc rfl
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans_eq ?_
  rw [mul_left_comm, ha2]
  ring

def LocalizedGap.Radial (G : LocalizedGap) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → G.trial.u x = G.trial.u y

theorem exists_radialGap (M : ℝ) : ∃ G : LocalizedGap, M ≤ G.R ∧ G.Radial := by
  obtain ⟨K,hK,hT⟩ := compact_radial_trials
  obtain ⟨C,hC,hcut⟩ := exists_angles
  obtain ⟨R,hM,hR,h1,h2,h3⟩ := ((Filter.eventually_ge_atTop M).and
    ((Filter.eventually_ge_atTop (13:ℝ)).and ((Filter.eventually_ge_atTop (384*K)).and
      ((Filter.eventually_ge_atTop (96*C)).and (Filter.eventually_ge_atTop (2/Hydrogen.atomicGap)))))).exists
  obtain ⟨u,hr,hu,hv,hn,he⟩ := hT R (by linarith)
  let T : AtomicTrial R K := ⟨u,hu,hv,hn,he⟩
  exact ⟨⟨R,K,hR,hK,h1,T,fun g hD _ hf =>
    T.uniform_smooth g hR hK hC h1 h2 h3 hcut hD hf⟩,hM,hr⟩

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap)

theorem product_permute (σ π : Equiv.Perm (Fin 3)) (x : Config 3) :
    G.trial.product g (π * σ : Equiv.Perm (Fin 3)) (permute σ x) = G.trial.product g π x :=
  Equiv.prod_comp σ (fun i => G.trial.site (g.position (π i)) (pos x i))

theorem product_isometry (hr : G.Radial) (T : R3 → R3) (τ : Equiv.Perm (Fin 3))
    (ht : ∀ x y, dist (T x) (T y) = dist x y) (hp : ∀ i, T (g.position i) = g.position (τ i))
    (S : Config 3 → Config 3) (hs : ∀ x i, pos (S x) i = T (pos x i))
    (π : Equiv.Perm (Fin 3)) (x : Config 3) :
    G.trial.product g (τ * π : Equiv.Perm (Fin 3)) (S x) = G.trial.product g π x := by
  unfold AtomicTrial.product cellProbe
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold AtomicTrial.site AtomicTrial.translate
  apply congrArg Complex.ofReal
  apply hr
  rw [← dist_eq_norm,← dist_eq_norm,hs,Equiv.Perm.mul_apply,← hp,ht]

end MolecularGround.Fractional.Trimer
