module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Any fixed power of the absolute logarithm grows more slowly than the
inverse positive endpoint variable. This is the elementary uniqueness
estimate used for convergent Laurent-log expansions. -/
theorem tendsto_self_mul_abs_log_pow (k : ℕ) :
    Tendsto (fun x : ℝ => x*|Real.log x|^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  cases k with
  | zero =>
    rw [show (fun x : ℝ => x*|Real.log x|^0)=id by funext x; simp]; exact (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0))
  | succ k =>
    let r : ℝ := 1/(k+1:ℝ)
    have hr : 0<r := by dsimp [r]; positivity
    have h := tendsto_log_mul_rpow_nhdsGT_zero hr
    have ha : Tendsto (fun x : ℝ => |Real.log x*x^r|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using h.abs
    have hp : Tendsto (fun x => |Real.log x*x^r|^(k+1)) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ha.pow (k+1)
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxp : 0<x := hx
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hxp.le _),mul_pow,
      ← Real.rpow_mul_natCast (show 0≤x from hxp.le)]
    have hmul : r*(k+1:ℝ)=1 := by dsimp [r]; field_simp
    rw [Nat.cast_succ,hmul,Real.rpow_one]
    ring

/-- On a sufficiently small positive interval, a geometric analytic tail
times any fixed logarithmic polynomial tends to zero. -/
theorem tendsto_mul_log_polynomial_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ→E} {K : ℝ} (hK : 0≤K) (j : ℕ)
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), ‖f x‖≤K*(x*|Real.log x|^j)) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => K*(x*|Real.log x|^j)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_self_mul_abs_log_pow j)
  have ht : Tendsto (fun x => ‖f x‖) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => norm_nonneg _) h
  exact tendsto_zero_iff_norm_tendsto_zero.2 ht

end MolecularGround
