module

public import MolecularGround.Analysis.GradientBound
public import MolecularGround.Analysis.RealFormSpace
public import MolecularGround.Statements.Potential

/-!
# Regular potentials with a lower bound are in `𝒞₂`

Let `v` be a regular potential. By Hardy's inequality `v b` is in `L²` for every test function `b`.
So the shifted form satisfies `⟪b, u⟫ = ∫ w u` with a function `w` in `L²`. Let the test functions
`uₖ` be a Cauchy sequence for the form and tend to zero in `L²`. Then their limit in the completed
form space is orthogonal to all test functions, and it is zero.
-/

open MeasureTheory Filter Topology UniformSpace
open scoped InnerProductSpace

public section

namespace MolecularGround

namespace IsRegularPotential

variable {mol : Molecule} {v : R3 → ℝ}

lemma memLp_mul (hv : IsRegularPotential mol v) (hvl : LocallyIntegrable v volume) {b : R3 → ℝ}
    (hb : IsTest b) : MemLp (fun x => v x * b x) 2 volume := by
  obtain ⟨C, hC⟩ := hv.bounded _ hb.compact
  have h1 : MemLp (fun x => mol.potential x * b x) 2 volume := by
    refine (memLp_finsetSum Finset.univ fun a _ =>
      (hb.hasH1Gradient.hardy isRelative_id (mol.position a)).1.const_mul (mol.charge a)).ae_eq
        (ae_of_all _ fun x => ?_)
    simp [Molecule.potential, Finset.sum_mul, dist_eq_norm, div_eq_mul_inv, mul_assoc]
  have h3 : MemLp (fun x => (v x + mol.potential x) * b x) 2 volume := by
    refine hb.memLp.of_le_mul (c := C) ?_ (hC.mono fun x hx => ?_)
    · simp only [add_mul]
      exact (hvl.aestronglyMeasurable.mul hb.memLp.aestronglyMeasurable).add h1.aestronglyMeasurable
    · by_cases h : x ∈ tsupport b
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hx h) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport h]
  exact (h3.sub h1).ae_eq (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring)

/-- **A regular potential whose form is bounded below is in `𝒞₂`.** -/
theorem inClosableClass (hv : IsRegularPotential mol v) (hvl : LocallyIntegrable v volume)
    (h0 : ∃ c : ℝ, ∀ a : R3 → ℝ, IsTest a → -c * ∫ x, ‖a x‖ ^ 2 ≤ potentialForm v a) :
    InClosableClass ℝ v := by
  refine ⟨hvl, h0, fun u hu hL => ?_⟩
  obtain ⟨c, hc⟩ := h0
  let d : SemiboundedForm := ⟨v, hvl, c + 1, fun a ha => (hc a ha).trans_eq' (by ring)⟩
  let w : ℕ → d.Test := fun k => ⟨u k, hu.1 k⟩
  obtain ⟨y, h1, h2⟩ := d.exists_limit (u := w) MemLp.zero hu hL
  have hy : y = 0 := Completion.denseRange_coe.eq_zero_of_inner_right ℝ fun b => by
    have hb := d.fn_test b
    have h3 : L2Limit Set.univ u 0 :=
      ⟨fun k => (hu.1 k).memLp, MemLp.zero, hL, by simp, by simp⟩
    have h4 : ∀ {f : R3 → ℝ}, MemLp f 2 volume →
        Tendsto (fun k => ∫ x, f x * u k x) atTop (𝓝 0) := fun hf => by
      simpa using h3.tendsto_integral_smul hf
    have h5 := ((tendsto_finsetSum Finset.univ fun i _ =>
      h4 ((hb.partialDeriv i).partialDeriv i).memLp).const_mul (-1 / 2)).add
        ((h4 (hv.memLp_mul hvl hb)).add ((h4 hb.memLp).const_mul (c + 1)))
    simp only [Finset.sum_const_zero, mul_zero, add_zero] at h5
    have h6 := (tendsto_const_nhds (x := (b : Completion d.Test))).inner (𝕜 := ℝ) h2
    refine tendsto_nhds_unique (h6.congr fun k => ?_) h5
    rw [Completion.inner_coe]
    refine (d.integral_testPair b (w k)).2.trans ?_
    change 1 / 2 * (∫ x, ∑ i, partialDeriv i (d.fn b) x * partialDeriv i (u k) x) +
      (∫ x, v x * (d.fn b x * u k x)) - -(c + 1) * ∫ x, d.fn b x * u k x = _
    have h7 : ∀ i, ∫ x, partialDeriv i (partialDeriv i (d.fn b)) x * u k x =
        -∫ x, partialDeriv i (d.fn b) x * partialDeriv i (u k) x := fun i =>
      (hu.1 k).hasH1Gradient.weak _ (hb.partialDeriv i) i
    have h8 := integral_finsetSum Finset.univ fun i _ =>
      (hb.partialDeriv i).memLp.integrable_mul ((hu.1 k).partialDeriv i).memLp
    simp only [Pi.mul_apply] at h8
    simp only [h7, Finset.sum_neg_distrib, mul_assoc, ← h8]
    ring
  have h3 := d.qform_tendsto_of_completion h2
  rw [hy, map_zero, norm_zero, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h3
  exact h3

end IsRegularPotential

end MolecularGround
