module
public import MolecularGround.Analysis.LaurentLogDifferentiation
public import MolecularGround.Analysis.LaurentLogDerivative
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace LaurentLogSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Every Laurent-log germ differentiates to its coefficientwise
derivative on a smaller positive interval. -/
theorem exists_germ_derivative (F : LaurentLogSeries E) :
    ∃ r>0, ∀ x∈Set.Ioo 0 r, HasDerivAt F.eval (F.derivativeSeries.eval x) x := by
  obtain ⟨C,hC,B,hB,h⟩ := F.geometric
  obtain ⟨C',hC',B',hB',h'⟩ := F.derivativeSeries.geometric
  let r := 1/(2*max B B')
  have hr : 0<r := by dsimp [r]; positivity
  have hrB : B*r<1 := by
    have he : max B B'*r=1/2 := by dsimp [r]; field_simp
    have hle := mul_le_mul_of_nonneg_right (le_max_left B B') hr.le
    linarith
  have hrB' : B'*r<1 := by
    have he : max B B'*r=1/2 := by dsimp [r]; field_simp
    have hle := mul_le_mul_of_nonneg_right (le_max_right B B') hr.le
    linarith
  refine ⟨r,hr,fun x hx=>?_⟩
  let a := x/2
  let b := (x+r)/2
  have ha : 0<a := by dsimp [a]; linarith [hx.1]
  have hab : a<b := by dsimp [a,b]; linarith
  have hxb : x∈Set.Ioo a b := ⟨by dsimp [a]; linarith [hx.1],by dsimp [b]; linarith [hx.2]⟩
  have hbr : b≤r := by dsimp [b]; linarith [hx.2]
  obtain ⟨K,hK,hbound⟩ := F.derivativeSeries.term_bound_on_interval hC' hB' ha hab h'
  have hgeo : Summable (fun n=>K*(B'*b)^n) :=
    (summable_geometric_of_norm_lt_one (show ‖B'*b‖<1 by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hB'.le (ha.trans hab).le)]
      exact (mul_le_mul_of_nonneg_left hbr hB'.le).trans_lt hrB')).mul_left K
  have hsum (y : ℝ) (hy : y∈Set.Ioo a b) : HasSum (fun n=>F.term n y) (F.eval y) :=
    F.hasSum_term hC hB (ha.trans hy.1)
      ((mul_le_mul_of_nonneg_left (hy.2.le.trans hbr) hB.le).trans_lt hrB) h
  have hterm (n : ℕ) (y : ℝ) (hy : y∈Set.Ioo a b) :
      HasDerivAt (F.term n) (F.derivativeSeries.term n y) y := by
    have he (A : LaurentLogSeries E) : A.termShift 0 n=A.term n := by
      funext s
      simp [termShift,term]
    simpa only [he F,he F.derivativeSeries] using F.termShift_hasDerivAt 0 n (ha.trans hy.1)
  have hderiv := hasDerivAt_tsum_of_isPreconnected hgeo isOpen_Ioo isPreconnected_Ioo
    hterm (fun n y hy=>hbound n y ⟨hy.1.le,hy.2.le⟩) hxb (hsum x hxb).summable hxb
  have htarget := (F.derivativeSeries.hasSum_term hC' hB' hx.1
    ((mul_le_mul_of_nonneg_left hx.2.le hB'.le).trans_lt hrB') h').tsum_eq
  rw [htarget] at hderiv
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hxb] with y hy
  exact (hsum y hy).tsum_eq.symm
end LaurentLogSeries
end MolecularGround
