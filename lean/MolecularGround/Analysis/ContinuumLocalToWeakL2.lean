module
public import MolecularGround.Analysis.ContinuumWeightedLocalCompactness
public import MolecularGround.Analysis.ContinuumThresholdEnergyAlgebra
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

/-- A uniformly square-integrable sequence converging strongly on all
balls converges weakly against every global square-integrable test. -/
theorem continuumLocalToWeakL2 (f : ℕ → R3 → ℂ) (u : R3 → ℂ)
    (hf : ∀ n,MemLp (f n) 2 volume) (hu : MemLp u 2 volume)
    (C : ℝ) (hC : 0≤C) (hB : ∀ n,‖(hf n).toLp _‖ ≤ C)
    (hL : ∀ R : ℝ,Tendsto (fun n=>∫ x in ball (0:R3) R,‖f n x-u x‖^2) atTop (𝓝 0))
    (g : R3 → ℂ) (hg : MemLp g 2 volume) :
    Tendsto (fun n=>∫ x,star (g x)*f n x) atTop (𝓝 (∫ x,star (g x)*u x)) := by
  let F := fun n=>(hf n).toLp (f n)
  let U := hu.toLp u
  let G := hg.toLp g
  let gk := fun k : ℕ=>(ball (0:R3) (k:ℝ)).indicator g
  have hgk (k : ℕ) : MemLp (gk k) 2 volume := hg.indicator measurableSet_ball.nullMeasurableSet
  let Gk := fun k=>(hgk k).toLp (gk k)
  have hGk : Tendsto Gk atTop (𝓝 G) := by
    have hl : L2Limit univ gk g := by
      apply L2Limit.of_dominated hg.norm (fun k=>(hgk k).aestronglyMeasurable)
      · intro k
        filter_upwards [] with x
        by_cases hx : x∈ball (0:R3) (k:ℝ)
        · simp [gk,hx]
        · simp [gk,hx]
      · filter_upwards [] with x
        apply tendsto_const_nhds.congr'
        obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
        filter_upwards [eventually_ge_atTop k] with n hn
        have hx : x∈ball (0:R3) (n:ℝ) := by
          rw [mem_ball,dist_zero_right]
          exact hk.trans_le (by exact_mod_cast hn)
        simp [gk,hx]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' gk hgk g hg).2 hl.tendsto
  have hLocal (k : ℕ) : Tendsto (fun n=>inner ℂ (Gk k) (F n-U)) atTop (𝓝 0) := by
    let K := ball (0:R3) (k:ℝ)
    let fk := fun n=>K.indicator (f n-u)
    have hfk (n : ℕ) : MemLp (fk n) 2 volume := ((hf n).sub hu).indicator measurableSet_ball.nullMeasurableSet
    have hfk0 : Tendsto (fun n=>(hfk n).toLp (fk n)) atTop (𝓝 (0:ContinuumL2)) := by
      have hlim : L2Limit univ fk (fun _=>0) := by
        apply L2Limit.of_integral_sq_sub hfk MemLp.zero
        apply (hL (k:ℝ)).congr
        intro n
        rw [←integral_indicator measurableSet_ball]
        apply integral_congr_ae
        filter_upwards [] with x
        by_cases hx : x∈K <;> simp [fk,K,hx]
      have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' fk hfk (fun _=>0) MemLp.zero).2 hlim.tendsto
      have h0 : (MemLp.zero : MemLp (fun _ : R3=> (0:ℂ)) 2 volume).toLp _ = (0:ContinuumL2) := by
        apply Lp.ext
        filter_upwards [(MemLp.zero : MemLp (fun _ : R3=> (0:ℂ)) 2 volume).coeFn_toLp,Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx hy
        rw [hx,hy]
      change Tendsto (fun n=>(hfk n).toLp (fk n)) atTop (𝓝 ((MemLp.zero : MemLp (fun _ : R3=> (0:ℂ)) 2 volume).toLp _)) at ht
      rwa [h0] at ht
    have ht := tendsto_const_nhds.inner (𝕜:=ℂ) hfk0 (f:=fun _ : ℕ=>Gk k)
    apply (by simpa using ht : Tendsto (fun n=>inner ℂ (Gk k) ((hfk n).toLp (fk n))) atTop (𝓝 0)).congr
    intro n
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hgk k).coeFn_toLp,(hfk n).coeFn_toLp,(hf n).coeFn_toLp,hu.coeFn_toLp,Lp.coeFn_sub (F n) U] with x hx1 hx2 hx3 hx4 hx5
    change inner ℂ ((Gk k) x) (((hfk n).toLp (fk n)) x)=inner ℂ ((Gk k) x) ((F n-U) x)
    rw [hx1,hx2,hx5]
    change inner ℂ (gk k x) (fk n x)=inner ℂ (gk k x) (((hf n).toLp (f n)) x - (hu.toLp u) x)
    rw [hx3,hx4]
    by_cases hx : x∈K <;> simp [fk,gk,K,hx]
  have hZero : Tendsto (fun n=>inner ℂ G (F n-U)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall (fun n=>ha.trans_le (norm_nonneg _))
    · intro ε hε
      have hsmall : Tendsto (fun k=>‖G-Gk k‖*(C+‖U‖)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x:=G)).sub hGk).norm.mul_const (C+‖U‖)
      obtain ⟨k,hk⟩ := ((tendsto_order.1 hsmall).2 (ε/2) (by linarith)).exists
      filter_upwards [(tendsto_order.1 ((hLocal k).norm)).2 (ε/2) (by simpa using half_pos hε)] with n hn
      have hDiff : ‖F n-U‖ ≤ C+‖U‖ := (norm_sub_le _ _).trans (add_le_add_left (hB n) _)
      have he : inner ℂ G (F n-U)=inner ℂ (G-Gk k) (F n-U)+inner ℂ (Gk k) (F n-U) := by
        rw [←inner_add_left,sub_add_cancel]
      rw [he]
      exact (norm_add_le _ _).trans_lt (by
        have h1 : ‖inner ℂ (G-Gk k) (F n-U)‖ ≤ ‖G-Gk k‖*(C+‖U‖) := (norm_inner_le_norm (G-Gk k) (F n-U)).trans (mul_le_mul_of_nonneg_left hDiff (norm_nonneg _))
        linarith)
  have hPair : Tendsto (fun n=>inner ℂ G (F n)) atTop (𝓝 (inner ℂ G U)) := by
    have ht := hZero.add_const (inner ℂ G U)
    simpa only [inner_sub_right,sub_add_cancel,zero_add] using ht
  have hEq (n : ℕ) : inner ℂ G (F n)=∫ x,star (g x)*f n x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp,(hf n).coeFn_toLp] with x hx hy
    rw [hx,hy,continuumComplex_inner_eq_star]
  have hEqU : inner ℂ G U=∫ x,star (g x)*u x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp,hu.coeFn_toLp] with x hx hy
    rw [hx,hy,continuumComplex_inner_eq_star]
  simpa only [hEq,hEqU] using hPair

end MolecularGround
