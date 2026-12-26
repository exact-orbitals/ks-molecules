module
public import MolecularGround.Analysis.GeometricPowerSeries
public import MolecularGround.Analysis.LogLaurentPrimitive
open Metric Filter Topology
open scoped ENNReal BigOperators
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A finite-log-degree convergent Laurent series with vector coefficients.
The lower Laurent exponent and log-degree bound are uniform across the
infinite power-series index. -/
structure LaurentLogSeries (E : Type*) [NormedAddCommGroup E] where
  lower : ℤ
  logDegree : ℕ
  coeff : ℕ→ℕ→E
  log_zero : ∀ n k, logDegree<k → coeff n k=0
  geometric : ∃ C≥0, ∃ B>0, ∀ n k, ‖coeff n k‖≤C*B^n

namespace LaurentLogSeries

/-- Logarithm stays an independent symbol, allowing the monodromy translation
to act explicitly rather than changing the real endpoint variable. -/
def evalWithLog (F : LaurentLogSeries E) (x l : ℝ) : E :=
  x^F.lower • ∑ k∈Finset.range (F.logDegree+1), l^k • (∑' n,x^n • F.coeff n k)

def eval (F : LaurentLogSeries E) (x : ℝ) : E := F.evalWithLog x (Real.log x)

/-- The coefficient of log^k in a primitive of x^m log^j after the Laurent
factor x^(m+1) is taken out. At resonance m=-1 this factor is one. -/
def primitiveLogCoeff (m : ℤ) (j k : ℕ) : ℝ :=
  if m=(-1) then (if k=j+1 then ((j+1:ℕ):ℝ)⁻¹ else 0) else (logAntiPoly m j).coeff k

lemma primitiveLogCoeff_abs_le (m : ℤ) (j k : ℕ) :
    |primitiveLogCoeff m j k|≤1+logAntiBound j := by
  unfold primitiveLogCoeff
  split_ifs with hm hk
  · rw [abs_inv,abs_of_nonneg (by positivity)]
    exact (inv_le_one_of_one_le₀ (show (1:ℝ)≤((j+1:ℕ):ℝ) by exact_mod_cast Nat.succ_pos j)).trans (by linarith [logAntiBound_nonneg j])
  · have h := logAntiBound_nonneg j
    simp; linarith
  · exact (abs_logAntiPoly_coeff_le m hm j k).trans (by linarith)

end LaurentLogSeries
end MolecularGround
