module
public import MolecularGround.Analysis.PairChartPrimitiveCorrection
open Filter Topology Metric Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The correction from the coherent endpoint charts matches on an
angular-radial neighborhood, rather than merely along each
center. No uniform lower bound on the center-specific radius is assumed. -/
theorem exists_jointChartPrimitiveCorrection {V : Set E} (hV : IsOpen V)
    {T : ℝ} (hT : 0<T) (P : E×ℝ→ℂ) (G : E→E×ℝ→ℂ)
    (hPs : ∀ a∈V,∀ u∈Ioo 0 T,ContDiffAt ℝ ∞ (fun b=>P (b,u)) a)
    (hs : ∀ a∈V,∃ R>0,∀ u,0<u → u<R → ContDiffAt ℝ ∞ (fun b=>G a (b,u)) a)
    (hd : ∀ a∈V,∃ R>0,∀ b u,‖b-a‖<R → b∈V → 0<u → u<R →
      u<T → HasDerivAt (fun v=>G a (b,v)-P (b,v)) 0 u)
    (hcoh : ∀ a∈V,∀ᶠ b in 𝓝 a,b∈V → ∃ R>0,∀ u,0<u → u<R → G b (b,u)=G a (b,u)) :
    ∃ c : E→ℂ,ContDiffOn ℝ ∞ c V ∧
      ∀ a∈V,∀ᶠ p in 𝓝[{p : E×ℝ | 0<p.2}] (a,0),G a p=P p+c p.1 := by
  obtain ⟨c,hc,hce⟩ := exists_chartPrimitiveCorrection hV hT P G hPs hs hd hcoh
  refine ⟨c,hc,fun a ha=>?_⟩
  obtain ⟨R,hR,hder⟩ := hd a ha
  have hn : ∀ᶠ p in 𝓝 (a,(0:ℝ)), p.1∈V ∧ ‖p.1-a‖<R ∧
      p.2 < min R T ∧ (p.1∈V → ∃ R>0,∀ u,0<u → u<R → G p.1 (p.1,u)=G a (p.1,u)) := by
    have hf : Tendsto (Prod.fst : E×ℝ→E) (𝓝 (a,0)) (𝓝 a) := continuous_fst.continuousAt
    have h1 : ∀ᶠ p : E×ℝ in 𝓝 (a,0),p.1∈V := hf.eventually (hV.mem_nhds ha)
    have h2 : ∀ᶠ p : E×ℝ in 𝓝 (a,0),‖p.1-a‖<R := by
      have h := hf.eventually (ball_mem_nhds a hR)
      exact h.mono fun x hx=>by simpa [mem_ball,dist_eq_norm] using hx
    have h3 : ∀ᶠ p : E×ℝ in 𝓝 (a,0),p.2 < min R T :=
      continuous_snd.continuousAt.eventually (Iio_mem_nhds (lt_min hR hT))
    exact h1.and (h2.and (h3.and (hf.eventually (hcoh a ha))))
  filter_upwards [nhdsWithin_le_nhds hn,self_mem_nhdsWithin] with p hp hp0
  obtain ⟨J,hJ,hj⟩ := hce p.1 hp.1
  obtain ⟨U,hU,hu⟩ := hp.2.2.2 hp.1
  let Q := min R T
  let v := min Q (min U J)/2
  have hQ : 0<Q := lt_min hR hT
  have hv : 0<v := half_pos (lt_min hQ (lt_min hU hJ))
  have hvQ : v<Q := by dsimp [v];linarith [min_le_left Q (min U J)]
  have hvU : v<U := by dsimp [v];linarith [(min_le_right Q (min U J)).trans (min_le_left _ _)]
  have hvJ : v<J := by dsimp [v];linarith [(min_le_right Q (min U J)).trans (min_le_right _ _)]
  let F := fun u=>G a (p.1,u)-P (p.1,u)
  have hF (u : ℝ) (hu : u∈Ioo 0 Q) : HasDerivAt F 0 u :=
    hder p.1 u hp.2.1 hp.1 hu.1 (hu.2.trans_le (min_le_left _ _)) (hu.2.trans_le (min_le_right _ _))
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu=>(hF u hu).differentiableAt.differentiableWithinAt)
    (fun u hu=>(hF u hu).deriv) ⟨hp0,hp.2.2.1⟩ ⟨hv,hvQ⟩
  change G a p-P p=G a (p.1,v)-P (p.1,v) at hconst
  rw [←hu v hv hvU,hj v hv hvJ] at hconst
  linear_combination hconst

end MolecularGround
