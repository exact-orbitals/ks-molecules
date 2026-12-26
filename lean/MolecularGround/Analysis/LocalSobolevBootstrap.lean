module

public import MolecularGround.Analysis.LocalSobolevOrders

/-!
# Local elliptic bootstrapping for a smooth scalar coefficient

A distributional L² solution of Δu=Wu with W smooth on a ball belongs to every finite
Sobolev order after cutting off inside the ball. The equation is used only on the support
of the relevant tests; neither the solution nor the coefficient needs global smoothness.
-/

open MeasureTheory Filter Topology Metric
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {u l W : EuclideanSpace ℝ ι → ℂ} {z : EuclideanSpace ℝ ι} {s : ℝ}

private lemma compact_subset_smaller_ball {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKs : K ⊆ ball z s) : ∃ r < s, K ⊆ ball z r := by
  by_cases hne : K.Nonempty
  · obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
    have hxs : dist x z < s := hKs hx
    refine ⟨(dist x z+s)/2,by linarith,fun y hy => ?_⟩
    have h := hmax hy
    change dist y z ≤ dist x z at h
    rw [mem_ball]
    linarith
  · refine ⟨s-1,by linarith,fun y hy => ?_⟩
    exact (hne ⟨y,hy⟩).elim

/-- Multiplication of a smooth coefficient on an open set by an interior compact cutoff
extends it to a global test function. -/
lemma IsTest.smul_of_contDiffOn {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ ι → ℝ} (ha : IsTest a) (has : tsupport a ⊆ Ω)
    (hW : ContDiffOn ℝ ∞ W Ω) : IsTest (fun x => a x • W x) := by
  refine ⟨contDiff_iff_contDiffAt.2 (fun x => ?_),ha.compact.smul_right⟩
  by_cases hx : x ∈ Ω
  · exact ha.smooth.contDiffAt.smul (hW.contDiffAt (hΩ.mem_nhds hx))
  · have hzero : (fun y => a y • W y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds (fun h => hx (has h))] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- Every compact cutoff has every finite Sobolev order. This is the qualitative bootstrap
for the scalar elliptic equation. -/
theorem local_sobolev_orders (hu : MemLp u 2 volume) (huc : HasCompactSupport u)
    (hl : MemLp l 2 volume) (hW : ContDiffOn ℝ ∞ W (ball z s))
    (heq : Set.EqOn l (fun x => W x * u x) (ball z s))
    (hw : HasWeakLaplacianIn (ball z s) u l) :
    ∀ k : ℕ, ∀ a : EuclideanSpace ℝ ι → ℝ, IsTest a → tsupport a ⊆ ball z s →
      HasSobolevOrder k (fun x => a x • u x) := by
  let P : ℕ → Prop := fun k => ∀ a : EuclideanSpace ℝ ι → ℝ, IsTest a →
    tsupport a ⊆ ball z s → HasSobolevOrder k (fun x => a x • u x)
  have h0 : P 0 := fun a ha _ => ha.memLp_smul_two hu
  have h1 : P 1 := by
    intro a ha has
    obtain ⟨r,hrs,has'⟩ := compact_subset_smaller_ball ha.compact.isCompact has
    obtain ⟨g,l',hh,-⟩ := exists_cutoff_hasH2_of_weak_ball hu huc hl hrs hw ha has'
    exact ⟨g,hh.hasH1Gradient,fun i => hh.hasH1Gradient.memLp_gradient i⟩
  have gain (k : ℕ) (hk : P (k+1)) : P (k+2) := by
    intro a ha has
    obtain ⟨b,hb,hbs,-,V,hV,hav,hb1⟩ :=
      exists_cutoff_eq_one isOpen_ball ha.compact.isCompact has
    obtain ⟨g,hg,hgk⟩ := hk b hb hbs
    let f := fun x => b x • u x
    let C := fun x => b x • W x
    let q := fun x => C x * f x
    have hC : IsTest C := hb.smul_of_contDiffOn isOpen_ball hbs hW
    have hf : HasSobolevOrder (k+1) f := ⟨g,hg,hgk⟩
    have hq : HasSobolevOrder (k+1) q := hf.mul_test hC
    have hlocal : HasWeakLaplacianIn (V ∩ ball z s) u l :=
      fun η hη hs => hw η hη (hs.trans Set.inter_subset_right)
    have hfeq : Set.EqOn f u (V ∩ ball z s) := by
      intro x hx
      simp [f,hb1 x hx.1]
    have hqeq : Set.EqOn q l (V ∩ ball z s) := by
      intro x hx
      rw [heq hx.2]
      simp [q,C,f,hb1 x hx.1]
    have hw' := hlocal.congr_on hfeq hqeq
    have hc := hg.cutoff_laplacian hq.memLp hw' ha (fun x hx => ⟨hav hx,has hx⟩)
    have hrhs : HasSobolevOrder k
        (fun x => a x • q x + (2 : ℝ) • ∑ i, partialDeriv i a x • g i x + Δ a x • f x) := by
      have hh := ((hq.of_succ.smul_test ha).add
        ((HasSobolevOrder.sum Finset.univ (fun i _ => (hgk i).smul_test (ha.partialDeriv i))).const_smul 2)).add
        (hf.of_succ.smul_test ha.laplacian)
      convert hh using 1
      funext x
      simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply]
    have hu' := hc.sobolev_gain k hrhs
    have he : (fun x => a x • f x) = fun x => a x • u x := by
      funext x
      by_cases hx : x ∈ tsupport a
      · simp [f,hb1 x (hav hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [he] at hu'
    exact hu'
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    cases k with
    | zero => exact h1
    | succ k => exact gain k ih

end MolecularGround
