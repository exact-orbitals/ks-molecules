module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.ChangeOrigin
open Metric Filter Topology
open scoped ENNReal BigOperators
@[expose] public noncomputable section
namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Convert a vector-valued scalar power series into the standard
formal-multilinear-series representation. -/
def scalarVectorSeries (a : ℕ→E) : FormalMultilinearSeries ℝ ℝ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)

lemma scalarVectorSeries_apply (a : ℕ→E) (n : ℕ) (x : ℝ) :
    scalarVectorSeries a n (fun _ => x)=x^n • a n := by
  simp [scalarVectorSeries,ContinuousMultilinearMap.mkPiRing_apply]

lemma scalarVectorSeries_norm_le (a : ℕ→E) (n : ℕ) :
    ‖scalarVectorSeries a n‖≤‖a n‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  simp only [scalarVectorSeries,ContinuousMultilinearMap.mkPiRing_apply,norm_smul,norm_prod]
  rw [mul_comm]

/-- A geometric coefficient bound provides a convergent analytic function
near the origin. This holds in a complete normed vector space, including the
weighted Hilbert spaces of the one-electron equation. -/
theorem analytic_geometric_series_radius (a : ℕ→E) {C B : ℝ}
    (hC : 0≤C) (hB : 0<B) (h : ∀ n, ‖a n‖≤C*B^n) :
    AnalyticOnNhd ℝ (fun x : ℝ => ∑' n,x^n • a n) (ball 0 (1/(2*B))) := by
  let r := 1/(2*B)
  have hr : 0<r := by dsimp [r]; positivity
  let r' : NNReal := ⟨r,hr.le⟩
  let p := scalarVectorSeries a
  have hrad : (r':ENNReal)≤p.radius := p.le_radius_of_bound C fun n => by
    have hn := (scalarVectorSeries_norm_le a n).trans (h n)
    have hmul := mul_le_mul_of_nonneg_right hn (pow_nonneg hr.le n)
    change ‖p n‖*r^n≤C
    refine hmul.trans ?_
    rw [mul_assoc,←mul_pow]
    have hb : B*r=1/2 := by dsimp [r]; field_simp
    rw [hb]
    exact mul_le_of_le_one_right hC (pow_le_one₀ (by norm_num) (by norm_num))
  have hradpos : 0<p.radius := lt_of_lt_of_le (by exact_mod_cast hr) hrad
  have hsub : ball (0:ℝ) r ⊆ eball 0 p.radius := by
    change ball (0:ℝ) (r':ℝ) ⊆ _
    rw [←eball_coe]
    exact eball_subset_eball hrad
  have heq : p.sum=fun x : ℝ => ∑' n,x^n • a n := by
    funext x
    change (∑' n,p n (fun _=>x))=_
    simp only [p,scalarVectorSeries_apply]
  exact heq ▸ (p.hasFPowerSeriesOnBall hradpos).analyticOnNhd.mono hsub

end MolecularGround
