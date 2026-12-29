module

public import MolecularGround.Fractional.TrimerTwoScaleBarrier
public import MolecularGround.Fractional.TrimerOverlapMaximum

/-! Uniform nearest-site comparison by two overlapping scalar supersolutions. -/

open Filter Set Topology Real
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private lemma scaled_max {V L : ℝ} {b u : R3 → ℝ} {x : R3}
    (hL : 0 < L) (hV : 0 < V) (hb : 0 ≤ b x) (hs : ContDiffAt ℝ 2 b x)
    (hΔ : Δ b x ≤ 2*V*b x)
    (hu : 0 < u x → ContDiffAt ℝ 2 u x ∧ 2*V*u x ≤ Δ u x)
    (h : (L • b) x < u x) : ¬ IsLocalMax (u - L • b) x := by
  obtain ⟨h₁,h₂⟩ := hu ((mul_nonneg hL.le hb).trans_lt h)
  apply no_scalar_positive_max (b := L • b) h₁ (hs.const_smul L) h₂ _ hV h
  rw [InnerProductSpace.laplacian_smul L hs,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hΔ hL.le]

private lemma floor_pos {κ d C : ℝ} (hk : 1/2 ≤ κ) (hd : 32 ≤ d) (hc : 2*C ≤ d) :
    0 < κ^2/2-1/d-C/d^2 := by
  have h : 0 < d := by linarith
  have h1 : 1/d ≤ 1/32 := by exact one_div_le_one_div_of_le (by norm_num) hd
  have h2 : C/d^2 ≤ 1/d := by
    rw [div_le_div_iff₀ (by positivity) h]
    nlinarith
  nlinarith

theorem eventually_scalarEnvelope {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) {κ K : ℝ} {u : R3 → ℝ},
    1/2 ≤ κ → 0 < K → Continuous u → (∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → u x < ε) →
    (∀ x, log D + 1/2 < siteDistance g x → siteDistance g x < D^4 → 0 < u x →
      ContDiffAt ℝ 2 u x ∧ 2*(κ^2/2-1/siteDistance g x-C/siteDistance g x^2)*u x ≤ Δ u x) →
    (∀ x, D^4/2 < siteDistance g x → 0 < u x →
      ContDiffAt ℝ 2 u x ∧ 2*(κ^2/2-1/siteDistance g x-(E*D)/siteDistance g x^2)*u x ≤ Δ u x) →
    (∀ x, siteDistance g x = log D + 1/2 → u x ≤ K * siteSum g κ x) →
    ∀ x, log D + 1/2 ≤ siteDistance g x → u x ≤ (12*K) * siteSum g κ x := by
  let M := max (scaleCost C) (scaleCost E)
  have hmC : C+32 ≤ M := (scaleCost_ge hC).trans (le_max_left _ _)
  have hmE : E+32 ≤ M := (scaleCost_ge hE).trans (le_max_right _ _)
  have hm : 0 < M := by linarith
  filter_upwards [eventually_ge_atTop (4*M),tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*M))] with D hD hlog g κ K u hk hK hu hDecay hI hO hb
  have hd : 1 ≤ D := by linarith
  have hd₀ : 0 < D := by linarith
  have hh := pow_le_pow_right₀ hd (by decide : 2 ≤ (4:ℕ))
  have h4 : 16*D ≤ D^4 := by nlinarith
  have hmD : M ≤ M*D := le_mul_of_one_le_right hm.le hd
  have hF : 2*M*D ≤ D^4/2 := by nlinarith
  have hL : log D + 1/2 ≤ D^4/2 := by linarith [log_le_sub_one_of_pos hd₀]
  have hL' : D^4/2 ≤ D^4 := by linarith
  let b := innerCorrection g κ M
  let c := outerCorrection g κ M
  let d := siteDistance g
  have hS (x) (hx : log D+1/2 ≤ d x) : 0 < siteSum g κ x :=
    Finset.sum_pos (fun i _ => radialSiteWeight_pos
      ((show 0 < siteDistance g x by change 0 < d x;linarith).trans_le (siteDistance_le g x i)))
        Finset.univ_nonempty
  have hB (x) (hx : log D+1/2 ≤ d x) (hy : d x ≤ D^4) :
      1/2 * siteSum g κ x ≤ b x ∧ b x ≤ 6 * siteSum g κ x := by
    obtain ⟨hl,hr⟩ := innerCorrection_bounds (κ := κ) g hm h4 hd₀
      (show 2*M ≤ d x by linarith) hy
    have hp := hS x hx
    have h1 : 0 ≤ 4*d x/D^4 := div_nonneg (by linarith) (by positivity)
    have h2 : 4*d x/D^4 ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨(mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h1) hp.le).trans hl,
      hr.trans (mul_le_mul_of_nonneg_right (by change 5/4+4*d x/D^4 ≤ 6;linarith) hp.le)⟩
  have hC' (x) (hx : D^4/2 ≤ d x) := outerCorrection_bounds (κ := κ) g hm hd₀ (hF.trans hx)
  have hp (x) (hx : log D+1/2 ≤ d x) (hy : d x ≤ D^4) : 0 ≤ b x :=
    (mul_nonneg (by norm_num) (hS x hx).le).trans (hB x hx hy).1
  have hq (x) (hx : D^4/2 ≤ d x) : 0 ≤ c x :=
    (mul_nonneg (by norm_num) (hS x (hL.trans hx)).le).trans (hC' x hx).1
  have hL0 : 0 < 2*K := by positivity
  have hf (x) (hx : log D+1/2 ≤ d x) : 0 < siteDistance g x := by change 0 < d x; linarith
  have hbs (x) (hx : log D+1/2 ≤ d x) : ContDiffAt ℝ 2 b x :=
    correctedSum_smooth g (hf x hx)
  have hcs (x) (hx : D^4/2 ≤ d x) : ContDiffAt ℝ 2 c x :=
    correctedSum_smooth g (hf x (hL.trans hx))
  have hComp : (∀ x, log D+1/2 ≤ d x → d x ≤ D^4 → u x ≤ ((2*K) • b) x) ∧
      (∀ x, D^4/2 ≤ d x → u x ≤ ((2*K) • c) x) := by
    apply overlapping_comparison (siteDistance_continuous g) hu hDecay hL hL'
    · exact fun x hx => ((hbs x hx.1).const_smul (2*K)).continuousAt.continuousWithinAt
    · exact fun x hx => ((hcs x hx).const_smul (2*K)).continuousAt.continuousWithinAt
    · exact fun x hx hy => mul_nonneg hL0.le (hp x hx hy)
    · exact fun x hx => mul_nonneg hL0.le (hq x hx)
    · intro x hx hy
      change log D + 1/2 < d x at hx
      apply scaled_max hL0 _ (hp x hx.le hy.le) (hbs x hx.le)
        (innerCorrection_operator g hk hC (le_max_left _ _) (by change 2*M ≤ d x;linarith) hy.le)
        (hI x hx hy)
      exact floor_pos hk (by change 32 ≤ d x;linarith) (by change 2*C ≤ d x;linarith)
    · intro x hx
      have hx' := hF.trans hx.le
      apply scaled_max hL0 _ (hq x hx.le) (hcs x hx.le)
        (outerCorrection_operator g hk hE (le_max_right _ _) hd hx') (hO x hx)
      exact floor_pos hk (by linarith)
        (by linarith [mul_le_mul_of_nonneg_right hmE hd₀.le])
    · intro x hx
      have h1 := (hB x hx.ge (hx.le.trans (hL.trans hL'))).1
      change u x ≤ 2*K*b x
      linarith only [hb x hx,mul_le_mul_of_nonneg_left h1 hK.le]
    · intro x hx
      apply mul_le_mul_of_nonneg_left _ hL0.le
      have h1 := (innerCorrection_bounds (κ := κ) g hm h4 hd₀
        (show 2*M ≤ siteDistance g x by linarith) (hx.le.trans hL')).2
      have h2 := (hC' x hx.ge).1
      rw [hx,show 4*(D^4/2)/D^4 = 2 by field_simp;ring] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (by norm_num) (hS x (hL.trans hx.ge)).le).trans h2)
    · intro x hx
      apply mul_lt_mul_of_pos_left _ hL0
      have h1 := (innerCorrection_bounds (κ := κ) g hm h4 hd₀
        (show 2*M ≤ siteDistance g x by linarith) hx.le).1
      have h2 := (hC' x (hL'.trans hx.ge)).2
      rw [hx,show 4*D^4/D^4 = 4 by field_simp] at h1
      exact h2.trans_lt ((mul_lt_mul_of_pos_right (by norm_num) (hS x
        ((hL.trans hL').trans hx.ge))).trans_le h1)
  intro x hx
  rcases le_total (d x) (D^4) with h|h
  · exact (hComp.1 x hx h).trans ((mul_le_mul_of_nonneg_left (hB x hx h).2
      hL0.le).trans_eq (by ring))
  · exact (hComp.2 x (hL'.trans h)).trans ((mul_le_mul_of_nonneg_left
      (hC' x (hL'.trans h)).2 hL0.le).trans (by nlinarith [mul_pos hK (hS x hx)]))

end MolecularGround.Fractional.ReciprocalCrossing
