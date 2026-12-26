module
public import MolecularGround.Analysis.PairCrossAnalytic
open Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround

def pairCrossCoeff {m : ℕ} (X : Config m) (U : Config 1) (k : ℕ) : ℝ :=
  ∑ ν : Fin m,multipole k (pos X ν) (pos U 0)

/-- The cross interaction has the exact multipole Taylor series. -/
theorem pairCrossCoulomb_hasFPowerSeriesAt {m : ℕ} (X : Config m) (U : Config 1)
    (h : ∀ ν,pos X ν≠0) :
    HasFPowerSeriesAt (pairCrossCoulomb X U)
      (FormalMultilinearSeries.ofScalars ℝ (pairCrossCoeff X U)) 0 := by
  have ha := pairCrossCoulomb_analyticAt X U 0 (fun ν=>by simpa using h ν)
  have he : (fun k=>iteratedDeriv k (pairCrossCoulomb X U) 0 / k.factorial)=pairCrossCoeff X U :=
    funext fun k=>pairCrossCoulomb_coeff X U h k
  exact he ▸ ha.hasFPowerSeriesAt

/-- The exact cross multipoles satisfy a geometric bound, so this part of
the characteristic series requires no additional coefficient hypothesis. -/
theorem pairCrossCoeff_geometric {m : ℕ} (X : Config m) (U : Config 1)
    (h : ∀ ν,pos X ν≠0) :
    ∃ C>0,∃ B>0,∀ k,‖pairCrossCoeff X U k‖≤C*B^k := by
  let p := FormalMultilinearSeries.ofScalars ℝ (pairCrossCoeff X U)
  have hp : 0<p.radius := (pairCrossCoulomb_hasFPowerSeriesAt X U h).radius_pos
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
  have hrpos : 0<(r:ℝ) := by exact_mod_cast hr
  obtain ⟨C,hC,hbound⟩ := p.norm_mul_pow_le_of_lt_radius hr'
  refine ⟨C,hC,(r:ℝ)⁻¹,inv_pos.2 hrpos,fun k=>?_⟩
  have h1 := hbound k
  rw [show ‖p k‖=‖pairCrossCoeff X U k‖ from FormalMultilinearSeries.ofScalars_norm _ _ _] at h1
  rw [inv_pow,←div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hrpos _)).2 h1

end MolecularGround
