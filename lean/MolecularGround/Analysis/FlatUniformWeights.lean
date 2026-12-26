module

public import MolecularGround.Analysis.FlatPointwiseEnergy

/-!
# The choice of the parameters

First `B` large, then `σ` small, then `R` large. The exponent and the multiplier are extended from
the region `r ≥ R` to smooth functions on the whole space.
-/

open Filter Topology
open scoped ContDiff Laplacian InnerProductSpace Gradient
@[expose] public noncomputable section
namespace MolecularGround
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
 [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 800000 in
/-- For large `B`, then small `σ`, then large `R` there are smooth functions `F` and `w` on the
whole space that agree with the exponent and with `4D/5r` for `r ≥ R` and satisfy the lower bound
there. -/
theorem flat_uniform_weights (D : ℝ) (hD : 0 < D) (η : E → ℝ) (hη : IsFlatAngularWeight η) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ sigma₀ > 0, ∀ sigma ∈ Set.Ioc 0 sigma₀,
      ∃ R₀ > 0, ∀ R ≥ R₀, ∃ F w : E → ℝ, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ w ∧
        (∀ x, R ≤ ‖x‖ → F x = flatExponent D B sigma R η x) ∧
        ∀ (x : E), R ≤ ‖x‖ → ∀ (v : E → H) (g : ι → E → H),
          (D^2/20)*(flatB B (sigma*R) R ‖x‖/‖x‖^2)*‖v x‖^2 ≤
            ‖drift F v g x‖^2 + freeGradientTerm F w g x + freeScalarTerm D F w x*‖v x‖^2 := by
  obtain ⟨C₁,hC₁,h1⟩ := flatAngular_derivative_bound hη 1 (by norm_num)
  obtain ⟨C₂,hC₂,h2⟩ := flatAngular_derivative_bound hη 2 (by norm_num)
  obtain ⟨A₂,hA₂,hA2⟩ := flatExponent_derivative_bound hη D 2 (by norm_num)
  obtain ⟨A₄,hA₄,hA4⟩ := flatExponent_derivative_bound hη D 4 (by norm_num)
  obtain ⟨W₂,hW₂,hW2⟩ := flatNormPower_bound (ι := ι) (-1) 2 (by norm_num)
  let d : ℝ := Fintype.card ι
  let K := d*A₂+1
  let M := D^2+d^2*A₄+d*(4*D/5)*W₂+1
  have hd : 0 ≤ d := by positivity
  have hK : 0 ≤ K := by positivity
  have hM : 0 ≤ M := by positivity
  let B₀ := 1+20*(M+4*D*K^2/D^2)/D^2
  refine ⟨B₀,by positivity,?_⟩
  intro B hB
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ B₀).trans hB
  have hBbig : 20*(M+4*D*K^2/D^2) ≤ D^2*B := by
    have hh := mul_le_mul_of_nonneg_left hB (sq_nonneg D)
    have he : D^2*B₀ = D^2+20*(M+4*D*K^2/D^2) := by dsimp [B₀]; field_simp
    rw [he] at hh
    linarith [sq_nonneg D]
  let sigma₀ := min 1 (min (D/100) (min (D/(20*(d*C₂+1)))
    (min (D^2/(40*(C₁^2+1))) (D^2/(80*((2*D+C₂)*C₁^2+1))))))
  refine ⟨sigma₀,by dsimp [sigma₀]; positivity,?_⟩
  intro sigma hσ
  have hs := hσ.1.le
  have hs1 : sigma ≤ 1 := hσ.2.trans (min_le_left _ _)
  have hsD : sigma ≤ D/100 := hσ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsC₂ : sigma ≤ D/(20*(d*C₂+1)) := hσ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsC₁ : sigma ≤ D^2/(40*(C₁^2+1)) := hσ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hsM : sigma ≤ D^2/(80*((2*D+C₂)*C₁^2+1)) := hσ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hσsmall : sigma*d*C₂ ≤ D/20 := by
    have hh := (le_div_iff₀ (show 0 < 20*(d*C₂+1) by positivity)).1 hsC₂
    nlinarith
  have hσdrift : 4*D*(sigma*C₁)^2 ≤ (D/10)*D^2 := by
    have hh := (le_div_iff₀ (show 0 < 40*(C₁^2+1) by positivity)).1 hsC₁
    have hsq := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ sigma*C₁^2 from by positivity)
    have he : sigma^2*C₁^2 ≤ D^2/40 := by nlinarith
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*D by positivity)
    nlinarith
  have hσmass : 4*sigma*((2*D+C₂)*C₁^2) ≤ D^2/20 := by
    have hh := (le_div_iff₀ (show 0 < 80*((2*D+C₂)*C₁^2+1) by positivity)).1 hsM
    nlinarith
  let R₀ := 1+B+4/D+40*B/D
  refine ⟨R₀,by positivity,?_⟩
  intro R hRR
  have hR : 0 < R := (by positivity : 0 < R₀).trans_le hRR
  have hBR : B ≤ R := (by dsimp [R₀]; linarith [show 0 ≤ 4/D by positivity,show 0 ≤ 40*B/D by positivity] : B ≤ R₀).trans hRR
  have hR1 : 1 ≤ R := (by dsimp [R₀]; linarith [show 0 ≤ 4/D by positivity,show 0 ≤ 40*B/D by positivity] : 1 ≤ R₀).trans hRR
  have hR4 : 4/D ≤ R := (by dsimp [R₀]; linarith [show 0 ≤ 40*B/D by positivity] : 4/D ≤ R₀).trans hRR
  have hRB : 40*B/D ≤ R := (by dsimp [R₀]; linarith [show 0 ≤ 4/D by positivity] : 40*B/D ≤ R₀).trans hRR
  let w₀ : E → ℝ := fun x => 4*D/(5*‖x‖)
  have hw_smooth : ContDiffOn ℝ ∞ w₀ {0}ᶜ := by
    intro x hx
    exact (contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_norm ℝ hx)) (mul_ne_zero (by norm_num) (norm_ne_zero_iff.2 hx))).contDiffWithinAt
  obtain ⟨F,hF,hF_eq⟩ := exists_smooth_extension (flatExponent_smooth hη hR (D := D) (B := B) (sigma := sigma)) (show 0 < R/2 by positivity)
  obtain ⟨w,hw,hw_eq⟩ := exists_smooth_extension hw_smooth (show 0 < R/2 by positivity)
  refine ⟨F,w,hF,hw,fun x hx => hF_eq x (by linarith),?_⟩
  intro x hx v g
  let r := ‖x‖
  have hr : 0 < r := hR.trans_le hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 hr
  have hF_loc : F =ᶠ[𝓝 x] flatExponent D B sigma R η := (isOpen_lt continuous_const continuous_norm).eventually_mem (show R/2 < ‖x‖ by linarith) |>.mono fun y hy => hF_eq y hy
  have hw_loc : w =ᶠ[𝓝 x] w₀ := (isOpen_lt continuous_const continuous_norm).eventually_mem (show R/2 < ‖x‖ by linarith) |>.mono fun y hy => hw_eq y hy
  have h1' : ‖∇ η x‖ ≤ C₁/r := by
    have hh := h1 x hx0
    rw [norm_iteratedFDeriv_one] at hh
    simpa [r,Real.rpow_neg_one,div_eq_mul_inv] using (flat_norm_gradient_le η x).trans hh
  have h2' : ‖iteratedFDeriv ℝ 2 η x‖ ≤ C₂/r^2 := by
    simpa [r,Real.rpow_neg hr.le,Real.rpow_natCast,div_eq_mul_inv] using h2 x hx0
  have hA2' : ‖iteratedFDeriv ℝ 2 F x‖ ≤ A₂/r := by
    rw [(hF_loc.iteratedFDeriv ℝ 2).eq_of_nhds]
    have hh := hA2 B sigma R hB0 hs hs1 hR hBR x hx
    simpa [r,show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one,div_eq_mul_inv] using hh
  have hA4' : ‖iteratedFDeriv ℝ 4 F x‖ ≤ A₄/r^3 := by
    rw [(hF_loc.iteratedFDeriv ℝ 4).eq_of_nhds]
    have hh := hA4 B sigma R hB0 hs hs1 hR hBR x hx
    simpa [r,show (1:ℝ)-4 = -(3:ℝ) by norm_num,Real.rpow_neg hr.le,Real.rpow_natCast,div_eq_mul_inv] using hh
  have hw_loc' : w =ᶠ[𝓝 x] (4*D/5) • (fun y : E => ‖y‖^(-1:ℝ)) := by
    filter_upwards [hw_loc,isOpen_compl_singleton.mem_nhds hx0] with y hy hy0
    rw [hy]
    simp [w₀,Real.rpow_neg_one,div_eq_mul_inv]
    ring
  have hW2' : ‖iteratedFDeriv ℝ 2 w x‖ ≤ (4*D/5)*W₂/r^3 := by
    rw [(hw_loc'.iteratedFDeriv ℝ 2).eq_of_nhds,
      iteratedFDeriv_const_smul_apply ((flatNormPower_smooth (-1:ℝ)).contDiffAt (isOpen_compl_singleton.mem_nhds hx0) |>.of_le (by simp)),
      norm_smul,Real.norm_of_nonneg (show 0 ≤ 4*D/5 by positivity)]
    have hh := hW2 x hx0
    have hh' : ‖iteratedFDeriv ℝ 2 (fun y : E => ‖y‖^(-1:ℝ)) x‖ ≤ W₂/r^3 := by
      simpa [r,show (-1:ℝ)-2=-(3:ℝ) by norm_num,Real.rpow_neg hr.le,Real.rpow_natCast,div_eq_mul_inv] using hh
    convert mul_le_mul_of_nonneg_left hh' (show 0 ≤ 4*D/5 by positivity) using 1 <;> ring
  have hLapF : |Δ F x| ≤ 2*K/r := by
    calc _ ≤ d*‖iteratedFDeriv ℝ 2 F x‖ := abs_laplacian_le_norm hF x
      _ ≤ d*(A₂/r) := mul_le_mul_of_nonneg_left hA2' hd
      _ ≤ _ := by unfold K; apply (le_div_iff₀ hr).2; field_simp; nlinarith
  have hLap2F := (abs_bilaplacian_le_norm hF x).trans (mul_le_mul_of_nonneg_left hA4' (sq_nonneg d))
  have hLapW := (abs_laplacian_le_norm hw x).trans (mul_le_mul_of_nonneg_left hW2' hd)
  have hwx : w x = 4*D/(5*r) := hw_eq x (by linarith)
  have hw2 : w x^2 ≤ D^2/r^2 := by
    rw [hwx]
    calc _ = ((4/5:ℝ)*D)^2/r^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg D]) (sq_nonneg r)
  have hE : -(1/4:ℝ)*Δ (Δ F) x+(1/2:ℝ)*Δ w x-w x^2 ≥ -M/r^2-M/r^3 := by
    have hL1 := (le_abs_self _).trans hLap2F
    have hL2 := (neg_abs_le _).trans' (neg_le_neg hLapW)
    change Δ (Δ F) x ≤ d^2*(A₄/r^3) at hL1
    change -(d*((4*D/5)*W₂/r^3)) ≤ Δ w x at hL2
    have hM1 : D^2 ≤ M := by unfold M; linarith [show 0 ≤ d^2*A₄ by positivity,show 0 ≤ d*(4*D/5)*W₂ by positivity]
    have hM2 : d^2*A₄/4+d*(4*D/5)*W₂/2 ≤ M := by
      unfold M
      linarith [show 0≤d^2*A₄ by positivity, show 0≤d*(4*D/5)*W₂ by positivity,sq_nonneg D]
    have h1 := div_le_div_of_nonneg_right hM1 (sq_nonneg r)
    have h2 := div_le_div_of_nonneg_right hM2 (by positivity : 0≤r^3)
    have hL1' := mul_le_mul_of_nonpos_left hL1 (by norm_num : -(1/4:ℝ) ≤ 0)
    have hL2' := mul_le_mul_of_nonneg_left hL2 (by norm_num : 0 ≤ (1/2:ℝ))
    have hh := add_le_add hL1' hL2'
    have he : -(1/4:ℝ)*(d^2*(A₄/r^3)) + (1/2:ℝ)*(-(d*((4*D/5)*W₂/r^3))) = -((d^2*A₄/4+d*(4*D/5)*W₂/2)/r^3) := by ring
    rw [he] at hh
    calc -M/r^2-M/r^3 = -(M/r^3)-M/r^2 := by ring
      _ ≤ _ := sub_le_sub ((neg_le_neg h2).trans hh) (hw2.trans h1)
  have hsmall : flatB B (sigma*R) R r/r ≤ D/20 := by
    have htau := flatTau_le_one hR hx
    have hN := mul_le_mul_of_nonneg_left htau (show 0 ≤ sigma*R by positivity)
    have hN' := mul_le_mul_of_nonneg_left hx hs
    have hB' := (div_le_iff₀ hD).1 hRB
    have hB'' := mul_le_mul_of_nonneg_left hx hD.le
    unfold flatB
    apply (div_le_iff₀ hr).2
    have hsd := mul_le_mul_of_nonneg_right hsD hr.le
    nlinarith
  exact flat_pointwise_energy hD hB0 hs hs1 hR hη hx hF hF_loc hwx hC₁ hC₂ h1' h2' hK
    (by rw [← flat_laplacian_congr hF_loc]; exact hLapF) (flat_laplacian_congr hF_loc)
    hsmall hσsmall hσdrift (by have hh := (div_le_iff₀ hD).1 hR4; have h := mul_le_mul_of_nonneg_right hx (sq_nonneg D); nlinarith)
    hσmass hM hE (hR1.trans hx) hBbig v g

end MolecularGround


