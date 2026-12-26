module
public import Mathlib.Analysis.Complex.HasPrimitives
public import MolecularGround.Analysis.ContinuumAnnulusLogContinuation
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumLogRect (a b c d : ℝ) : Set ℂ :=
  {z | a≤z.re ∧ z.re≤b ∧ c≤z.im ∧ z.im≤d}

theorem continuumLogRect_rectangle_subset (a b c d : ℝ) {z w : ℂ}
    (hz : z∈continuumLogRect a b c d) (hw : w∈continuumLogRect a b c d) :
    z.Rectangle w⊆continuumLogRect a b c d := by
  intro p hp
  change p.re∈uIcc z.re w.re ∧ p.im∈uIcc z.im w.im at hp
  change a≤z.re ∧ z.re≤b ∧ c≤z.im ∧ z.im≤d at hz
  change a≤w.re ∧ w.re≤b ∧ c≤w.im ∧ w.im≤d at hw
  exact ⟨(le_min hz.1 hw.1).trans hp.1.1,hp.1.2.trans (max_le hz.2.1 hw.2.1),
    (le_min hz.2.2.1 hw.2.2.1).trans hp.2.1,hp.2.2.trans (max_le hz.2.2.2 hw.2.2.2)⟩

theorem continuumLogRect_horizontal_integrable (a b c d : ℝ) (f : ℂ→ℂ)
    (hf : ContinuousOn f (continuumLogRect a b c d))
    (x₀ x₁ y : ℝ) (h0 : x₀∈Icc a b) (h1 : x₁∈Icc a b) (hy : y∈Icc c d) :
    IntervalIntegrable (fun x : ℝ=>f ((x:ℂ)+(y:ℂ)*Complex.I)) volume x₀ x₁ := by
  apply ContinuousOn.intervalIntegrable
  apply hf.comp (by fun_prop : ContinuousOn (fun x : ℝ=>((x:ℂ)+(y:ℂ)*Complex.I)) (uIcc x₀ x₁))
  intro x hx
  have hx' : x∈Icc a b := ⟨(le_min h0.1 h1.1).trans hx.1,hx.2.trans (max_le h0.2 h1.2)⟩
  simpa [continuumLogRect,Complex.mul_re,Complex.mul_im] using (show a≤x ∧ x≤b ∧ c≤y ∧ y≤d from ⟨hx'.1,hx'.2,hy.1,hy.2⟩)

theorem continuumLogRect_vertical_integrable (a b c d : ℝ) (f : ℂ→ℂ)
    (hf : ContinuousOn f (continuumLogRect a b c d))
    (x y₀ y₁ : ℝ) (hx : x∈Icc a b) (h0 : y₀∈Icc c d) (h1 : y₁∈Icc c d) :
    IntervalIntegrable (fun y : ℝ=>f ((x:ℂ)+(y:ℂ)*Complex.I)) volume y₀ y₁ := by
  apply ContinuousOn.intervalIntegrable
  apply hf.comp (by fun_prop : ContinuousOn (fun y : ℝ=>((x:ℂ)+(y:ℂ)*Complex.I)) (uIcc y₀ y₁))
  intro y hy
  have hy' : y∈Icc c d := ⟨(le_min h0.1 h1.1).trans hy.1,hy.2.trans (max_le h0.2 h1.2)⟩
  simpa [continuumLogRect,Complex.mul_re,Complex.mul_im] using (show a≤x ∧ x≤b ∧ c≤y ∧ y≤d from ⟨hx.1,hx.2,hy'.1,hy'.2⟩)

/-- The rectangular integral identity makes the wedge primitive additive
between any three points of a closed log rectangle. -/
theorem continuumLogRect_wedge_add (a b c d : ℝ) (f : ℂ→ℂ)
    (hf : AnalyticOnNhd ℂ f (continuumLogRect a b c d))
    (p z w : ℂ) (hp : p∈continuumLogRect a b c d) (hz : z∈continuumLogRect a b c d)
    (hw : w∈continuumLogRect a b c d) :
    p.wedgeIntegral w f-p.wedgeIntegral z f=z.wedgeIntegral w f := by
  have hcon := hf.differentiableOn.isConservativeOn
  let z₁ : ℂ := (z.re:ℂ)+(p.im:ℂ)*Complex.I
  let w₁ : ℂ := (w.re:ℂ)+(z.im:ℂ)*Complex.I
  change a≤p.re ∧ p.re≤b ∧ c≤p.im ∧ p.im≤d at hp
  change a≤z.re ∧ z.re≤b ∧ c≤z.im ∧ z.im≤d at hz
  change a≤w.re ∧ w.re≤b ∧ c≤w.im ∧ w.im≤d at hw
  have hz₁ : z₁∈continuumLogRect a b c d := by
    simpa [z₁,continuumLogRect,Complex.mul_re,Complex.mul_im] using ⟨hz.1,hz.2.1,hp.2.2.1,hp.2.2.2⟩
  have hw₁ : w₁∈continuumLogRect a b c d := by
    simpa [w₁,continuumLogRect,Complex.mul_re,Complex.mul_im] using ⟨hw.1,hw.2.1,hz.2.2.1,hz.2.2.2⟩
  have hcirc := hcon z₁ w₁ (continuumLogRect_rectangle_subset a b c d hz₁ hw₁)
  have hsum : z₁.wedgeIntegral w₁ f+w₁.wedgeIntegral z₁ f=0 := by rw [hcirc,neg_add_cancel]
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq] at hsum
  have hzr : z₁.re=z.re := by simp [z₁,Complex.mul_re]
  have hzi : z₁.im=p.im := by simp [z₁,Complex.mul_im]
  have hwr : w₁.re=w.re := by simp [w₁,Complex.mul_re]
  have hwi : w₁.im=z.im := by simp [w₁,Complex.mul_im]
  rw [hzr,hzi,hwr,hwi] at hsum
  have hH := intervalIntegral.integral_add_adjacent_intervals
    (continuumLogRect_horizontal_integrable a b c d f hf.continuousOn p.re z.re p.im ⟨hp.1,hp.2.1⟩ ⟨hz.1,hz.2.1⟩ ⟨hp.2.2.1,hp.2.2.2⟩)
    (continuumLogRect_horizontal_integrable a b c d f hf.continuousOn z.re w.re p.im ⟨hz.1,hz.2.1⟩ ⟨hw.1,hw.2.1⟩ ⟨hp.2.2.1,hp.2.2.2⟩)
  have hV := intervalIntegral.integral_add_adjacent_intervals
    (continuumLogRect_vertical_integrable a b c d f hf.continuousOn w.re p.im z.im ⟨hw.1,hw.2.1⟩ ⟨hp.2.2.1,hp.2.2.2⟩ ⟨hz.2.2.1,hz.2.2.2⟩)
    (continuumLogRect_vertical_integrable a b c d f hf.continuousOn w.re z.im w.im ⟨hw.1,hw.2.1⟩ ⟨hz.2.2.1,hz.2.2.2⟩ ⟨hw.2.2.1,hw.2.2.2⟩)
  unfold Complex.wedgeIntegral
  rw [←hH,←hV]
  simp only [smul_eq_mul] at hsum ⊢
  rw [mul_add]
  linear_combination hsum

/-- At a point on a real-parameter path confined locally to the rectangle,
the wedge primitive has the expected derivative even on an angular edge. -/
theorem continuumLogRect_wedge_path_deriv (a b c d : ℝ) (f : ℂ→ℂ)
    (hf : AnalyticOnNhd ℂ f (continuumLogRect a b c d))
    (p : ℂ) (hp : p∈continuumLogRect a b c d)
    (γ : ℝ→ℂ) (r : ℝ) (γ' : ℂ)
    (hγ : HasDerivAt γ γ' r) (hz : γ r∈continuumLogRect a b c d)
    (hNear : ∀ᶠ t in 𝓝 r,γ t∈continuumLogRect a b c d) :
    HasDerivAt (fun t=>p.wedgeIntegral (γ t) f) (f (γ r)*γ') r := by
  have hfa := hf _ hz
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hfa.eventually_analyticAt
  have hfb : AnalyticOnNhd ℂ f (ball (γ r) ε) := fun x hx=>hball hx
  have hPrim := hfb.differentiableOn.isConservativeOn.hasDerivAt_wedgeIntegral hfb.continuousOn (mem_ball_self hε)
  let Q := fun z=>(γ r).wedgeIntegral z f
  have hQ : HasDerivAt Q (f (γ r)) (γ r) := hPrim
  have hd := (hQ.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hγ
  have hd' : HasDerivAt (fun t=>Q (γ t)) (f (γ r)*γ') r := by
    convert hd using 1
    · rfl
    · change f (γ r)*γ'=γ'*f (γ r)
      ring
  have hconst := hd'.const_add (p.wedgeIntegral (γ r) f)
  apply hconst.congr_of_eventuallyEq
  filter_upwards [hNear] with t ht
  have h := continuumLogRect_wedge_add a b c d f hf p (γ r) (γ t) hp hz ht
  unfold Q
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end MolecularGround
