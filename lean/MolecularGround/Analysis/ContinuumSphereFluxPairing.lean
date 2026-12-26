module
public import MolecularGround.Analysis.ContinuumSphereDerivative
public import MolecularGround.Analysis.ContinuumSphereGreen
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
@[expose] public noncomputable section
namespace MolecularGround
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def continuumSpherePair (f g : ContinuumSphere → H) : ℝ :=
  ∫ dir, inner ℝ (f dir) (g dir) ∂continuumSphereMeasure

theorem continuumSpherePair_integrable (f g : ContinuumSphere → H)
    (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun dir => inner ℝ (f dir) (g dir)) continuumSphereMeasure := by
  exact (hf.inner hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuumSpherePair_symm (f g : ContinuumSphere → H) :
    continuumSpherePair f g=continuumSpherePair g f := by
  unfold continuumSpherePair
  apply integral_congr_ae
  filter_upwards [] with dir
  exact real_inner_comm _ _

theorem continuumSpherePair_add_right (f g h : ContinuumSphere → H)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    continuumSpherePair f (fun dir=>g dir+h dir)=continuumSpherePair f g+continuumSpherePair f h := by
  unfold continuumSpherePair
  simp only [inner_add_right]
  exact integral_add (continuumSpherePair_integrable f g hf hg) (continuumSpherePair_integrable f h hf hh)

theorem continuumSpherePair_sub_right (f g h : ContinuumSphere → H)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    continuumSpherePair f (fun dir=>g dir-h dir)=continuumSpherePair f g-continuumSpherePair f h := by
  unfold continuumSpherePair
  simp only [inner_sub_right]
  exact integral_sub (continuumSpherePair_integrable f g hf hg) (continuumSpherePair_integrable f h hf hh)

theorem continuumSpherePair_smul_right (f g : ContinuumSphere → H) (a : ℝ) :
    continuumSpherePair f (fun dir=>a • g dir)=a*continuumSpherePair f g := by
  unfold continuumSpherePair
  simp only [real_inner_smul_right]
  exact integral_const_mul _ _

theorem continuumSpherePair_smul_left (f g : ContinuumSphere → H) (a : ℝ) :
    continuumSpherePair (fun dir=>a • f dir) g=a*continuumSpherePair f g := by
  rw [continuumSpherePair_symm,continuumSpherePair_smul_right,continuumSpherePair_symm g f]

theorem continuumSpherePair_self_nonneg (f : ContinuumSphere → H) :
    0 ≤ continuumSpherePair f f := integral_nonneg fun _=>real_inner_self_nonneg

theorem continuumSpherePair_self (f : ContinuumSphere → H) :
    continuumSpherePair f f = ∫ dir, ‖f dir‖^2 ∂continuumSphereMeasure := by
  unfold continuumSpherePair
  simp only [real_inner_self_eq_norm_sq]

theorem continuumSpherePair_hasDerivAt (F G F' G' : ℝ → ContinuumSphere → H)
    (r d : ℝ) (hd : 0<d)
    (hF : ContinuousOn (fun p : ℝ × ContinuumSphere=>F p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ))
    (hG : ContinuousOn (fun p : ℝ × ContinuumSphere=>G p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ))
    (hF' : ContinuousOn (fun p : ℝ × ContinuumSphere=>F' p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ))
    (hG' : ContinuousOn (fun p : ℝ × ContinuumSphere=>G' p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ))
    (hdF : ∀ t∈Icc (r-d) (r+d),∀ dir,HasDerivAt (fun s=>F s dir) (F' t dir) t)
    (hdG : ∀ t∈Icc (r-d) (r+d),∀ dir,HasDerivAt (fun s=>G s dir) (G' t dir) t) :
    HasDerivAt (fun t=>continuumSpherePair (F t) (G t))
       (continuumSpherePair (F' r) (G r)+continuumSpherePair (F r) (G' r)) r := by
  have h := continuumSphere_integral_hasDerivAt
    (fun t dir=>inner ℝ (F t dir) (G t dir))
    (fun t dir=>inner ℝ (F' t dir) (G t dir)+inner ℝ (F t dir) (G' t dir)) r d hd
    (hF.inner hG) ((hF'.inner hG).add (hF.inner hG')) (fun t ht dir=> by simpa only [add_comm] using (hdF t ht dir).inner ℝ (hdG t ht dir))
  have hr : r∈Icc (r-d) (r+d) := by constructor <;> linarith
  have hslice (K : ℝ → ContinuumSphere → H)
      (hK : ContinuousOn (fun p : ℝ × ContinuumSphere=>K p.1 p.2) (Icc (r-d) (r+d) ×ˢ univ)) : Continuous (K r) := by
    rw [←continuousOn_univ]
    exact hK.comp (continuous_const.prodMk continuous_id).continuousOn (fun dir _=>⟨hr,mem_univ _⟩)
  rw [integral_add (continuumSpherePair_integrable _ _ (hslice _ hF') (hslice _ hG))
      (continuumSpherePair_integrable _ _ (hslice _ hF) (hslice _ hG'))] at h
  exact h
end MolecularGround
