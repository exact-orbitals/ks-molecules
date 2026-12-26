module

public import MolecularGround.Analysis.FlatUniformWeights
public import MolecularGround.Analysis.FlatIntegration

/-!
# The estimate for flat functions

The weighted estimate for `-½Δ + ½D²` on functions with compact support in `r ≥ R`, with a constant
that does not depend on the large exponent `B`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

/-- **The estimate for flat functions.** -/
theorem scalarFlatEstimate : ScalarFlatEstimate := by
  intro ι hι dec H hH hI hC D hD η hη
  refine ⟨D^2/20,by positivity,?_⟩
  obtain ⟨B₀,hB₀,h⟩ := flat_uniform_weights (H := H) D hD η hη
  refine ⟨B₀,hB₀,?_⟩
  intro B hB
  obtain ⟨sigma₀,hsigma₀,hσ⟩ := h B hB
  refine ⟨sigma₀,hsigma₀,?_⟩
  intro sigma hsigma
  obtain ⟨R₀,hR₀,hR⟩ := hσ sigma hsigma
  refine ⟨R₀,hR₀,?_⟩
  intro R hRR
  obtain ⟨F,w,hF,hw,hF_eq,hpoint⟩ := hR R hRR
  intro v lv dv hv hc hvs
  exact flat_integrate_coercive hD (hB₀.le.trans hB) hsigma.1.le (hR₀.trans_le hRR)
    hF hw hF_eq hpoint hv hc hvs

end MolecularGround
