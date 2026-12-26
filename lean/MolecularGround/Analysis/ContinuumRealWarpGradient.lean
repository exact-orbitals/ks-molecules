module
public import MolecularGround.Analysis.ContinuumRealWarpLimit
public import MolecularGround.Analysis.ContinuumRealWarpJets
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

def continuumRealWarpGradValueCoeff (θ : ℝ→ℝ) (σ : ℝ) (i : Fin 3) (x : R3) : ℝ :=
  σ*deriv θ ‖x‖*continuumRealWarpScale θ σ x*continuumDirection x i

def continuumRealWarpGradCrossCoeff (θ : ℝ→ℝ) (σ : ℝ) (i j : Fin 3) (x : R3) : ℝ :=
  σ*(‖x‖*deriv θ ‖x‖)*continuumRealWarpScale θ σ x^2*continuumDirection x i*continuumDirection x j

def continuumRealWarpGradient (θ : ℝ→ℝ) (σ : ℝ) (u : R3→ℂ) (g : Fin 3→R3→ℂ)
    (i : Fin 3) (x : R3) : ℂ :=
  continuumRealWarpScale θ σ x^2 • g i (continuumRealWarpMap θ σ x)+
  continuumRealWarpGradValueCoeff θ σ i x • u (continuumRealWarpMap θ σ x)+
  ∑ j : Fin 3,continuumRealWarpGradCrossCoeff θ σ i j x • g j (continuumRealWarpMap θ σ x)

theorem continuumRealWarpTheta_deriv_zero (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R r : ℝ) (hflat : ∀ x≤R,θ x=0) (hr : r≤R) : deriv θ r=0 := by
  have hU : UniqueDiffWithinAt ℝ (Iic R) r := uniqueDiffOn_Iic R r hr
  have hD : HasDerivWithinAt θ 0 (Iic R) r :=
    (hasDerivWithinAt_const r (Iic R) (0:ℝ)).congr (fun t ht=>hflat t ht) (hflat r hr)
  have hD' : HasDerivWithinAt θ (deriv θ r) (Iic R) r :=
    (hθ.differentiable (by simp) r).hasDerivAt.hasDerivWithinAt
  exact (hD'.derivWithin hU).symm.trans (hD.derivWithin hU)

theorem continuumRealWarpTheta_deriv_bound (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (R T r : ℝ) (hR : 0<R) (hT : 0≤T) (hflat : ∀ x≤R,θ x=0)
    (hτ : ∀ x,|x*deriv θ x|≤T) : |deriv θ r|≤T/R := by
  by_cases hr : r≤R
  · rw [continuumRealWarpTheta_deriv_zero θ hθ R r hflat hr,abs_zero]
    positivity
  · have hrp : 0<r := hR.trans (lt_of_not_ge hr)
    have hp := hτ r
    rw [abs_mul,abs_of_pos hrp] at hp
    apply (le_div_iff₀ hR).2
    calc |deriv θ r| * R ≤ |deriv θ r| * r := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hr)) (abs_nonneg _)
         _ ≤ T := by rwa [mul_comm]

theorem continuumRealWarpGradValueCoeff_measurable (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (σ : ℝ) (i : Fin 3) :
    Measurable (continuumRealWarpGradValueCoeff θ σ i) := by
  have hD : Measurable (deriv θ) := (hθ.continuous_deriv (by simp)).measurable
  have hL := continuumRealWarpScale_measurable θ hθ.continuous.measurable σ
  unfold continuumRealWarpGradValueCoeff continuumDirection
  fun_prop

theorem continuumRealWarpGradCrossCoeff_measurable (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ) (σ : ℝ) (i j : Fin 3) :
    Measurable (continuumRealWarpGradCrossCoeff θ σ i j) := by
  have hD : Measurable (deriv θ) := (hθ.continuous_deriv (by simp)).measurable
  have hL := continuumRealWarpScale_measurable θ hθ.continuous.measurable σ
  unfold continuumRealWarpGradCrossCoeff continuumDirection
  fun_prop

theorem continuumRealWarpGradValueCoeff_bound (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ R T M : ℝ) (hR : 0<R) (hT : 0≤T) (hB : ∀ r,|θ r|≤M)
    (hτ : ∀ r,|r*deriv θ r|≤T) (hflat : ∀ r≤R,θ r=0) (i : Fin 3) (x : R3) :
    |continuumRealWarpGradValueCoeff θ σ i x|≤|σ| * (T/R)*Real.exp (|σ| * M) := by
  have hD := continuumRealWarpTheta_deriv_bound θ hθ R T ‖x‖ hR hT hflat hτ
  have hL := (continuumRealWarpScale_bounds θ σ M hB x).2
  have hL0 := (continuumRealWarpScale_pos θ σ x).le
  have hd : |continuumDirection x i|≤1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using continuumDirection_coord_norm_le x i
  unfold continuumRealWarpGradValueCoeff
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (continuumRealWarpScale_pos θ σ x)]
  calc
    _ ≤ |σ| * (T/R)*Real.exp (|σ| * M)*1 := by gcongr
    _ = _ := mul_one _

theorem continuumRealWarpGradCrossCoeff_bound (θ : ℝ→ℝ) (σ T M : ℝ) (hT : 0≤T)
    (hB : ∀ r,|θ r|≤M) (hτ : ∀ r,|r*deriv θ r|≤T) (i j : Fin 3) (x : R3) :
    |continuumRealWarpGradCrossCoeff θ σ i j x|≤|σ| * T*Real.exp (|σ| * M)^2 := by
  have hL := (continuumRealWarpScale_bounds θ σ M hB x).2
  have hL0 := (continuumRealWarpScale_pos θ σ x).le
  have hi : |continuumDirection x i|≤1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using continuumDirection_coord_norm_le x i
  have hj : |continuumDirection x j|≤1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using continuumDirection_coord_norm_le x j
  unfold continuumRealWarpGradCrossCoeff
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (continuumRealWarpScale θ σ x))]
  calc
    _ ≤ |σ| * T*Real.exp (|σ| * M)^2*1*1 := by gcongr; exact hτ _
    _ = _ := by ring

theorem continuumRealWarpGradient_classical (θ : ℝ→ℝ) (hθ : ContDiff ℝ ∞ θ)
    (σ R : ℝ) (hR : 0<R) (hflat : ∀ r≤R,θ r=0)
    (u : R3→ℂ) (hu : ContDiff ℝ ∞ u) (i : Fin 3) (x : R3) :
    continuumRealWarpGradient θ σ u (fun j=>partialDeriv j u) i x=
      partialDeriv i (continuumRealWarp θ σ u) x := by
  by_cases hx : x=0
  · have h := continuumRealWarp_classicalJet_eq_id θ hθ σ R hR hflat u hu x (by rw [hx,norm_zero];exact hR.le)
    have he := congrFun h (some i)
    change partialDeriv i (continuumRealWarp θ σ u) x=partialDeriv i u x at he
    rw [he]
    unfold continuumRealWarpGradient continuumRealWarpGradValueCoeff continuumRealWarpGradCrossCoeff
    rw [continuumRealWarpScale_eq_one θ σ R hflat x (by rw [hx,norm_zero];exact hR.le),
      continuumRealWarpMap_eq_id θ σ R hflat x (by rw [hx,norm_zero];exact hR.le)]
    rw [continuumRealWarpTheta_deriv_zero θ hθ R ‖x‖ hflat (by rw [hx,norm_zero];exact hR.le)]
    simp
  · rw [continuumRealWarp_partialDeriv θ hθ σ u hu x hx i]
    unfold continuumRealWarpGradient continuumRealWarpGradValueCoeff continuumRealWarpGradCrossCoeff
    rw [fderiv_apply_eq_sum]
    simp only [continuumDirection,PiLp.smul_apply,smul_eq_mul,smul_add,Finset.smul_sum,Complex.real_smul]
    push_cast
    have he : (∑ j : Fin 3,(σ:ℂ)*((‖x‖:ℂ)*(deriv θ ‖x‖:ℝ))*(continuumRealWarpScale θ σ x:ℂ)^2*((‖x‖:ℂ)⁻¹*(x i:ℂ))*((‖x‖:ℂ)⁻¹*(x j:ℂ))*partialDeriv j u (continuumRealWarpMap θ σ x)) =
      (σ:ℂ)*(deriv θ ‖x‖:ℝ)*(continuumRealWarpScale θ σ x:ℂ)*((‖x‖:ℂ)⁻¹*(x i:ℂ))*(continuumRealWarpScale θ σ x:ℂ)*
        (∑ j : Fin 3,(x j:ℂ)*partialDeriv j u (continuumRealWarpMap θ σ x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [show (‖x‖:ℂ)≠0 by exact_mod_cast (norm_ne_zero_iff.2 hx)]
    rw [he]
    simp_rw [Finset.mul_sum]
    ring

end MolecularGround
