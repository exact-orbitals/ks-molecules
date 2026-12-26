module
public import MolecularGround.Analysis.PairLaurentPrimitiveGlue
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Match a global primitive to a coherent family of local endpoint
charts. The radial interval is allowed to vary by angle, and no common
Laurent valuation or common radius is assumed. -/
theorem exists_chartPrimitiveCorrection {V : Set E} (hV : IsOpen V)
    {T : ℝ} (hT : 0<T) (P : E×ℝ→ℂ) (G : E→E×ℝ→ℂ)
    (hPs : ∀ a∈V,∀ u∈Set.Ioo 0 T,ContDiffAt ℝ ∞ (fun b=>P (b,u)) a)
    (hs : ∀ a∈V,∃ R>0,∀ u,0<u → u<R → ContDiffAt ℝ ∞ (fun b=>G a (b,u)) a)
    (hd : ∀ a∈V,∃ R>0,∀ b u,‖b-a‖<R → b∈V → 0<u → u<R →
      u<T → HasDerivAt (fun v=>G a (b,v)-P (b,v)) 0 u)
    (hcoh : ∀ a∈V,∀ᶠ b in 𝓝 a, b∈V → ∃ R>0,∀ u,0<u → u<R →
      G b (b,u)=G a (b,u)) :
    ∃ c : E→ℂ,ContDiffOn ℝ ∞ c V ∧
      ∀ a∈V,∃ R>0,∀ u,0<u → u<R → G a (a,u)=P (a,u)+c a := by
  classical
  have hLocal (a : E) (ha : a∈V) : ∃ c : ℂ,∃ R>0,∀ u,0<u → u<R →
      G a (a,u)=P (a,u)+c := by
    obtain ⟨R,hR,hder⟩ := hd a ha
    let Q := min R T
    have hQ : 0<Q := lt_min hR hT
    let v := Q/2
    have hv : v∈Set.Ioo 0 Q := ⟨half_pos hQ,by dsimp [v]; linarith⟩
    let F := fun u=>G a (a,u)-P (a,u)
    have hF (u : ℝ) (hu : u∈Set.Ioo 0 Q) : HasDerivAt F 0 u :=
      hder a u (by simpa using hR) ha hu.1 (hu.2.trans_le (min_le_left _ _))
        (hu.2.trans_le (min_le_right _ _))
    refine ⟨F v,Q,hQ,fun u hu huQ=>?_⟩
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu=>(hF u hu).differentiableAt.differentiableWithinAt)
      (fun u hu=>(hF u hu).deriv) ⟨hu,huQ⟩ hv
    exact (sub_eq_iff_eq_add.mp hconst).trans (add_comm _ _)
  let c : E→ℂ := fun a=>if ha : a∈V then Classical.choose (hLocal a ha) else 0
  have hc (a : E) (ha : a∈V) : ∃ R>0,∀ u,0<u → u<R → G a (a,u)=P (a,u)+c a := by
    simpa only [c,dif_pos ha] using Classical.choose_spec (hLocal a ha)
  refine ⟨c,fun a ha=>?_,hc⟩
  obtain ⟨R,hR,hder⟩ := hd a ha
  obtain ⟨S,hS,hsmooth⟩ := hs a ha
  let Q := min R (min S T)
  have hQ : 0<Q := lt_min hR (lt_min hS hT)
  let v := Q/2
  have hv : v∈Set.Ioo 0 Q := ⟨half_pos hQ,by dsimp [v]; linarith⟩
  have hvS : v<S := hv.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hvT : v<T := hv.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsm := (hsmooth v hv.1 hvS).sub (hPs a ha v ⟨hv.1,hvT⟩)
  have he : c =ᶠ[𝓝 a] fun b=>G a (b,v)-P (b,v) := by
    filter_upwards [hcoh a ha,hV.mem_nhds ha,ball_mem_nhds a hR] with b hb hbV hbR
    have hbR' : ‖b-a‖<R := by simpa only [mem_ball,dist_eq_norm] using hbR
    obtain ⟨U,hU,hcb⟩ := hb hbV
    obtain ⟨J,hJ,hjc⟩ := hc b hbV
    let q := min Q (min U J)/2
    have hq : 0<q := half_pos (lt_min hQ (lt_min hU hJ))
    have hqQ : q<Q := by dsimp [q]; linarith [min_le_left Q (min U J)]
    have hqU : q<U := by dsimp [q]; linarith [(min_le_right Q (min U J)).trans (min_le_left U J)]
    have hqJ : q<J := by dsimp [q]; linarith [(min_le_right Q (min U J)).trans (min_le_right U J)]
    let F := fun u=>G a (b,u)-P (b,u)
    have hF (u : ℝ) (hu : u∈Set.Ioo 0 Q) : HasDerivAt F 0 u :=
      hder b u hbR' hbV hu.1 (hu.2.trans_le (min_le_left _ _))
        (hu.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu=>(hF u hu).differentiableAt.differentiableWithinAt)
      (fun u hu=>(hF u hu).deriv) ⟨hq,hqQ⟩ hv
    change G a (b,q)-P (b,q)=G a (b,v)-P (b,v) at hconst
    rw [←hcb q hq hqU,hjc q hq hqJ] at hconst
    linear_combination hconst
  exact ((hsm.congr_of_eventuallyEq he).contDiffWithinAt)

end MolecularGround
