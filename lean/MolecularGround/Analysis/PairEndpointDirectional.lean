module
public import MolecularGround.Analysis.PairEndpointTransport
open Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairEndpointExpression
variable {m : ℕ} {a₀ : Config m×Config 1}
local notation "𝓐" => Config m×Config 1

def xDerivative (v : 𝓐) (a : 𝓐) : ℝ :=
  fderiv ℝ (fun b : 𝓐=>Real.log ‖b.1‖) a v

def yDerivative (v : 𝓐) (a : 𝓐) : ℝ :=
  fderiv ℝ (fun b : 𝓐=>Real.log ‖b.2‖) a v

def κDerivative (D d : ℝ) (v : 𝓐) (a : 𝓐) : ℝ :=
  fderiv ℝ (pairPhaseResidue D d) a v

lemma xDerivative_smooth (ha : a₀∈pairNonparallel m) (v : 𝓐) :
    ContDiffAt ℝ ∞ (xDerivative v) a₀ := by
  exact (((contDiffOn_log_norm_fst (V:=pairNonparallel m) (fun _ h=>h)).fderiv_of_isOpen
    (pairNonparallel_open m) (m:=∞) (by simp)).clm_apply contDiffOn_const).contDiffAt
    ((pairNonparallel_open m).mem_nhds ha)

lemma yDerivative_smooth (ha : a₀∈pairNonparallel m) (v : 𝓐) :
    ContDiffAt ℝ ∞ (yDerivative v) a₀ := by
  exact (((contDiffOn_log_norm_snd (V:=pairNonparallel m) (fun _ h=>h)).fderiv_of_isOpen
    (pairNonparallel_open m) (m:=∞) (by simp)).clm_apply contDiffOn_const).contDiffAt
    ((pairNonparallel_open m).mem_nhds ha)

lemma κDerivative_smooth (D d : ℝ) (ha : a₀∈pairNonparallel m) (v : 𝓐) :
    ContDiffAt ℝ ∞ (κDerivative D d v) a₀ :=
  by
    have h : ContDiffAt ℝ ∞ (pairPhaseResidue D d) a₀ := (pairPhaseResidue_analyticAt D d ha).contDiffAt
    exact (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

/-- The exact first tag-direction operator at the right endpoint.
The two independent logs are explicit, and the coefficient
(1-u)/u is the integer-valued Laurent factor u⁻¹-1. -/
def directionalExpr (D d : ℝ) (ha : a₀∈pairNonparallel m) (v : 𝓐)
    (G : PairEndpointExpression 𝓐 a₀) : PairEndpointExpression 𝓐 a₀ :=
  let X := angularFactor (xDerivative v) (xDerivative_smooth ha v)
  let Y := angularFactor (yDerivative v) (yDerivative_smooth ha v)
  let K := angularFactor (pairPhaseResidue D d) (pairPhaseResidue_analyticAt D d ha).contDiffAt
  let K' := angularFactor (κDerivative D d v) (κDerivative_smooth D d ha v)
  let L := monomial (a₀:=a₀) 0 1 0
  let U := (monomial (a₀:=a₀) (-1) 0 0).sub (monomial 0 0 0)
  let R := (Y.sub X).mul U
  ((G.derivAngular v).add ((K'.mul L).mul G)).sub (R.mul (G.derivEuler.add (K.mul G))) |>.add
    ((X.sub R).mul G.derivTau)

theorem eval_directionalExpr (D d : ℝ) (ha : a₀∈pairNonparallel m) (v : 𝓐)
    (G : PairEndpointExpression 𝓐 a₀) {a : 𝓐} {u : ℝ} (hu : u≠0) (τ l : ℝ) :
    (G.directionalExpr D d ha v).eval a u τ l =
      (G.derivAngular v).eval a u τ l +
      (κDerivative D d v a*l) • G.eval a u τ l -
      ((yDerivative v a-xDerivative v a)*(u⁻¹-1)) •
        (G.derivEuler.eval a u τ l+pairPhaseResidue D d a • G.eval a u τ l) +
      (xDerivative v a-(yDerivative v a-xDerivative v a)*(u⁻¹-1)) • G.derivTau.eval a u τ l := by
  unfold directionalExpr
  simp only [eval_add,eval_sub,eval_mul _ _ _ hu,eval_angularFactor,eval_monomial,zpow_neg,zpow_one,zpow_zero,
    pow_zero,pow_one,mul_one,one_mul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_inv,Complex.ofReal_one]

end PairEndpointExpression
end MolecularGround
