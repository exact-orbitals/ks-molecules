module
public import MolecularGround.Analysis.ContinuumPolynomialWeight
open Filter
open scoped ContDiff Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- A logarithmic weight with arbitrary sufficiently small derivative
margin outside an arbitrarily prescribed inner radius. -/
theorem continuumPolynomialWeight_exists (L₀ ε : ℝ) (hε : 0<ε) :
    ∃ L μ, 1≤L ∧ L₀≤L ∧ ContDiff ℝ ∞ μ ∧
      (∀ r<L,μ r=0) ∧ (∀ r<L,deriv μ r=0) ∧ (∀ r,0≤μ r) ∧
      (∀ r, |deriv μ r| ≤ ε) ∧
      (∀ r≥L, |deriv μ r| * Real.sqrt r ≤ ε) ∧
      (∀ r≥0,Real.exp (μ r) ≤ 1+r) ∧
      ∀ r≥0,r*Real.exp (-μ r)≤2*L := by
  obtain ⟨M,hM,hMd⟩ := smoothTransition_deriv_bound
  let L := max (max 1 L₀) (((2*M+1)/ε)^2)
  let μ := continuumPolynomialLogWeight L
  have hL : 1≤L := (le_max_left _ _).trans (le_max_left _ _)
  have hL₀ : L₀≤L := (le_max_right _ _).trans (le_max_left _ _)
  have hLpos : 0<L := zero_lt_one.trans_le hL
  have hLbound : (2*M+1)/ε≤Real.sqrt L := by
    apply Real.le_sqrt_of_sq_le
    exact le_max_right _ _
  have hmargin : (2*M+1)/Real.sqrt L≤ε := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hLpos)).2
    have h := (div_le_iff₀ hε).1 hLbound
    simpa [mul_comm] using h
  obtain ⟨hb,hGrow,hTail⟩ := continuumPolynomialLogWeight_bounds hL hM hMd
  have hD (r : ℝ) (hr : r<L) : deriv μ r=0 := by
    have he : μ=ᶠ[𝓝 r] fun _=>0 := by
      filter_upwards [gt_mem_nhds hr] with t ht
      exact continuumPolynomialLogWeight_flat hLpos ht.le
    rw [he.deriv_eq,deriv_const]
  refine ⟨L,μ,hL,hL₀,continuumPolynomialLogWeight_contDiff hLpos,
    fun r hr=>continuumPolynomialLogWeight_flat hLpos hr.le,hD,
    continuumPolynomialLogWeight_nonneg hLpos,?_,fun r hr=>(hb r hr).trans hmargin,hGrow,hTail⟩
  intro r
  by_cases hr : r<L
  · rw [hD r hr,abs_zero]
    exact hε.le
  · have hr' : L≤r := le_of_not_gt hr
    have hsr : 1≤Real.sqrt r := by simpa using Real.sqrt_le_sqrt (hL.trans hr')
    exact (le_mul_of_one_le_right (abs_nonneg _) hsr).trans ((hb r hr').trans hmargin)

end MolecularGround
