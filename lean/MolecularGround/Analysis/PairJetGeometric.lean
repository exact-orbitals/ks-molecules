module
public import MolecularGround.Analysis.PairAnalyticJets
open Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- Taylor coefficients of any real analytic scalar germ satisfy a
geometric bound, with constants depending on the germ. -/
theorem analyticAt_scalarCoeff_geometric {f : ℝ→ℝ} (h : AnalyticAt ℝ f 0) :
    ∃ A>0,∃ B>0,∀ n,‖iteratedDeriv n f 0/n.factorial‖≤A*B^n := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun n=>iteratedDeriv n f 0/n.factorial)
  have hp : 0<p.radius := h.hasFPowerSeriesAt.radius_pos
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
  have hrpos : 0<(r:ℝ) := by exact_mod_cast hr
  obtain ⟨A,hA,hbound⟩ := p.norm_mul_pow_le_of_lt_radius hr'
  refine ⟨A,hA,(r:ℝ)⁻¹,inv_pos.2 hrpos,fun n=>?_⟩
  have h1 := hbound n
  rw [show ‖p n‖=‖iteratedDeriv n f 0/n.factorial‖ from FormalMultilinearSeries.ofScalars_norm _ _ _] at h1
  rw [inv_pow,←div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hrpos _)).2 h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every fixed jet of an analytic interaction has geometrically bounded
Taylor coefficients in the selected radius direction. -/
theorem directionalWord_coeff_geometric {f : E→ℝ} {x v : E}
    (hf : AnalyticAt ℝ f x) (w : List E) :
    ∃ A>0,∃ B>0,∀ n,‖iteratedDeriv n (fun t : ℝ=>directionalWord w f (x+t•v)) 0/n.factorial‖≤A*B^n :=
  analyticAt_scalarCoeff_geometric (analyticAt_directionalWord_line hf w)

end MolecularGround
