module
public import MolecularGround.Analysis.PairProjectedTransport
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Filter Topology
open scoped InnerProductSpace ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Reciprocal distance on a real line is analytic at every noncollision
point. The proof uses the positive quadratic norm-square, not a choice of
complex square-root branch. -/
theorem analyticAt_invNorm_line (x z : R3) (t : ℝ) (h : x-t•z≠0) :
    AnalyticAt ℝ (fun s : ℝ=>1/‖x-s•z‖) t := by
  let q (s : ℝ) := ‖x‖^2-2*s*⟪x,z⟫_ℝ+s^2*‖z‖^2
  have hq (s : ℝ) : q s=‖x-s•z‖^2 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right]
    dsimp [q]
    ring
  have hqpos : 0<q t := by rw [hq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 h)
  have ha : AnalyticAt ℝ q t := by
    unfold q
    fun_prop
  have h1 := (ha.log hqpos).mul (analyticAt_const (v:=(-1/2:ℝ)))
  have h2 := h1.rexp
  apply h2.congr
  have hnear : ∀ᶠ s in 𝓝 t,0<q s := ha.continuousAt.eventually (lt_mem_nhds hqpos)
  filter_upwards [hnear] with s hs
  have hnorm : 0<‖x-s•z‖ := by
    rw [hq] at hs
    exact lt_of_le_of_ne (norm_nonneg _) (fun he=>by rw [←he,zero_pow (by decide)] at hs; exact (lt_irrefl _ hs))
  change Real.exp (Real.log (q s) * (-1/2))=1/‖x-s•z‖
  rw [hq,Real.log_pow]
  push_cast
  rw [show 2*Real.log ‖x-s•z‖*(-1/2:ℝ)= -Real.log ‖x-s•z‖ by ring,
    Real.exp_neg,Real.exp_log hnorm,one_div]

/-- Cross-tag Coulomb interaction as a function of the radius ratio. -/
def pairCrossCoulomb {m : ℕ} (X : Config m) (U : Config 1) (t : ℝ) : ℝ :=
  ∑ ν : Fin m,1/‖pos X ν-t•pos U 0‖

theorem pairCrossCoulomb_analyticAt {m : ℕ} (X : Config m) (U : Config 1) (t : ℝ)
    (h : ∀ ν,pos X ν-t•pos U 0≠0) : AnalyticAt ℝ (pairCrossCoulomb X U) t := by
  unfold pairCrossCoulomb
  convert (Finset.analyticAt_sum Finset.univ fun ν _=>analyticAt_invNorm_line (pos X ν) (pos U 0) t (h ν)) using 1
  funext s
  simp only [Finset.sum_apply]

/-- Its Taylor coefficients are exactly the multipoles used in the
doubly expanded equation. -/
theorem pairCrossCoulomb_coeff (X : Config m) (U : Config 1)
    (h : ∀ ν,pos X ν≠0) (k : ℕ) :
    iteratedDeriv k (pairCrossCoulomb X U) 0 / k.factorial =
      ∑ ν : Fin m,multipole k (pos X ν) (pos U 0) := by
  unfold pairCrossCoulomb multipole
  have hc (ν : Fin m) : AnalyticAt ℝ (fun s : ℝ=>1/‖pos X ν-s•pos U 0‖) 0 :=
    analyticAt_invNorm_line _ _ _ (by simpa using h ν)
  rw [iteratedDeriv_fun_sum]
  · exact Finset.sum_div _ _ _
  · intro ν hν
    exact (hc ν).contDiffAt

end MolecularGround
