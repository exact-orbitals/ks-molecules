module

public import MolecularGround.Fractional.TrimerTaggedTrial
public import MolecularGround.Fractional.TrimerSiteFiberFloor

/-! Absolute slice errors for localized spin trials and the inner density estimate. -/

open MeasureTheory Filter Real
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Hydrogen AtomicTrial

variable {D R K : ℝ} (T : AtomicTrial R K) (g : EquilateralTrimer D)
variable (v : Fin 3 × Bool → SpinAmplitude) (hv : ∀ a, ‖v a‖ = 1)
variable (P : PhysicalPair g)

include hv in
theorem tagged_trial_error :
    ∀ᵐ x, ‖taggedFiber P.neutral x - T.localizedFiber g v hv x‖^2 =
      3 * ∫ y, ‖P.neutral.spinor (putAt 0 x y) - T.localizedSpinor g v (putAt 0 x y)‖^2 := by
  filter_upwards [taggedFiber_coe P.neutral] with x hx
  let f := taggedFiber P.neutral x - T.localizedFiber g v hv x
  have hh := toReal_eLpNorm_sq (Lp.memLp f)
  rw [← Lp.norm_toLp _ (Lp.memLp f), Lp.toLp_coeFn] at hh
  rw [← integral_const_mul]
  refine hh.trans (integral_congr_ae ?_)
  filter_upwards [hx, T.localizedFiber_coe g v hv x,
    Lp.coeFn_sub (taggedFiber P.neutral x) (T.localizedFiber g v hv x)] with y hy ht hs
  unfold f
  rw [hs,Pi.sub_apply,hy,ht]
  norm_num
  rw [← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (by norm_num)]

/-- Only an absolute error near the sites is needed to initiate the
exterior estimate. The unit amplitudes may depend on the chosen ground state. -/
def LocalizedTrialApproximation : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
    (∀ j, ‖g.position j‖ ≤ D) → ∀ P : PhysicalPair g,
      ∃ (R K : ℝ) (T : AtomicTrial R K) (v : Fin 3 × Bool → SpinAmplitude),
        2*R ≤ D ∧ (∀ a, ‖v a‖ = 1) ∧
        (∀ y, |T.u y - exp (-‖y‖)/√π| ≤ B/D^2) ∧
        ∀ᵐ x, (∃ i, dist x (g.position i) ≤ log D + 1) →
          3 * (∫ y, ‖P.neutral.spinor (putAt 0 x y) - T.localizedSpinor g v (putAt 0 x y)‖^2) ≤
            (B/D^2)^2

theorem LocalizedTrialApproximation.inner (h : LocalizedTrialApproximation) :
    InnerSiteApproximation := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [h] with D hd g hg P
  obtain ⟨R,K,T,v,hD,hv,hu,he⟩ := hd g hg P
  filter_upwards [he,tagged_trial_error T g v hv P] with x hx ht i hi
  have hs := ht.trans_le (hx ⟨i,by linarith⟩)
  have hh : ‖taggedFiber P.neutral x - T.localizedFiber g v hv x‖ ≤ B/D^2 :=
    le_of_sq_le_sq hs (by positivity)
  have hl := T.localizedFiber_floor g v hv hD x i
  have hn := norm_sub_norm_le (T.localizedFiber g v hv x) (taggedFiber P.neutral x)
  rw [norm_sub_rev] at hn
  rw [dist_eq_norm,mul_div_assoc]
  unfold AtomicTrial.translate at hl
  linarith [(abs_le.mp (hu (x-g.position i))).1]

end MolecularGround.Fractional.Trimer
