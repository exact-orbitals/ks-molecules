module
public import MolecularGround.Analysis.PairEndpointCoefficientFamily
public import MolecularGround.Analysis.PairPrimitiveCoefficientMatch
public import MolecularGround.Analysis.PairLaurentGermDerivative
open Filter Topology Metric
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
open LaurentLogSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Endpoint germs have one globally defined resonance coefficient
on the open angle set; all choices of local representation agree. -/
theorem exists_globalEndpointFamily {V : Set E} (hV : IsOpen V) {P : E×ℝ→ℂ}
    {pmin : ℤ} (hP : ∀ a∈V,IsSmoothLaurentSectionAt P a pmin) :
    ∃ G : E→LaurentLogSeries ℂ,
      (∀ a∈V,(G a).lower=pmin) ∧
      (∀ n k,ContDiffOn ℝ ∞ (fun a=>(G a).coeff n k) V) ∧
      ∀ a∈V,∃ R>0,∀ t,0<t → t<R → (G a).eval t=P (a,t) := by
  classical
  have hex (a : E) (ha : a∈V) :
      ∃ F : LaurentLogSeries ℂ,F.lower=pmin ∧ ∃ R>0,∀ t,0<t → t<R → F.eval t=P (a,t) := by
    obtain ⟨K,c,hc,hz,δ,hδ,h⟩ := (hP a ha).exists_coefficientFamily
    obtain ⟨F,hF,hfc,R,hR,he⟩ := h a (by simpa using hδ)
    exact ⟨F,hF,R,hR,he⟩
  let G : E→LaurentLogSeries ℂ := fun a=>if ha : a∈V then Classical.choose (hex a ha)
    else ⟨pmin,0,fun _ _=>0,fun _ _ _=>rfl,0,le_rfl,1,zero_lt_one,by simp⟩
  have hG (a : E) (ha : a∈V) : (G a).lower=pmin ∧ ∃ R>0,∀ t,0<t → t<R → (G a).eval t=P (a,t) := by
    simpa [G,ha] using Classical.choose_spec (hex a ha)
  refine ⟨G,fun a ha=>(hG a ha).1,fun n k a ha=>?_,fun a ha=>(hG a ha).2⟩
  obtain ⟨K,c,hc,hz,δ,hδ,h⟩ := (hP a ha).exists_coefficientFamily
  have he : (fun b=>(G b).coeff n k)=ᶠ[𝓝 a] c n k := by
    filter_upwards [hV.mem_nhds ha,Metric.ball_mem_nhds a hδ] with b hb hb'
    have hb'' : ‖b-a‖<δ := by simpa [Metric.mem_ball,dist_eq_norm] using hb'
    obtain ⟨F,hF,hfc,R,hR,hfe⟩ := h b hb''
    obtain ⟨S,hS,hge⟩ := (hG b hb).2
    have hh : (G b).eval =ᶠ[𝓝[>] (0:ℝ)] F.eval := by
      filter_upwards [eventually_pos_lt (min R S) (lt_min hR hS)] with t ht
      exact (hge t ht.1 (ht.2.trans_le (min_le_right _ _))).trans
        (hfe t ht.1 (ht.2.trans_le (min_le_left _ _))).symm
    exact ((G b).coeff_eq_of_eventually_eval_eq F ((hG b hb).1.trans hF.symm) hh n k).trans (hfc n k)
  exact ((hc n k).congr_of_eventuallyEq he).contDiffWithinAt

/-- Correct a true interior primitive using a single smooth angular
coefficient of the endpoint family. This does not evaluate an
infinite series at an angle-dependent radius. -/
theorem exists_globalPrimitiveCorrection {V : Set E} (hV : IsOpen V)
    {P : E×ℝ→ℂ} {pmin : ℤ} (hP : ∀ a∈V,IsSmoothLaurentSectionAt P a pmin)
    (F : E→LaurentLogSeries ℂ) (hF : ∀ a∈V,(F a).lower=pmin)
    (hFs : ∀ n k,ContDiffOn ℝ ∞ (fun a=>(F a).coeff n k) V)
    (hd : ∀ a∈V,∃ R>0,∀ t,0<t → t<R →
      HasDerivAt (fun s=>P (a,s)) ((F a).derivativeSeries.eval t) t) :
    ∃ c : E→ℂ,ContDiffOn ℝ ∞ c V ∧
      ∀ a∈V,∃ R>0,∀ t,0<t → t<R → (F a).eval t=P (a,t)+c a := by
  obtain ⟨G,hG,hGs,hGe⟩ := exists_globalEndpointFamily hV hP
  let c : E→ℂ := if pmin≤0 then fun a=>(F a).coeff (-pmin).toNat 0-(G a).coeff (-pmin).toNat 0
    else fun _=>0
  refine ⟨c,?_,fun a ha=>?_⟩
  · by_cases h : pmin≤0
    · exact (by simpa [c,h] using (hFs (-pmin).toNat 0).sub (hGs (-pmin).toNat 0))
    · simpa [c,h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E=>(0:ℂ)) V)
  · obtain ⟨R,hR,hge⟩ := hGe a ha
    obtain ⟨S,hS,hpd⟩ := hd a ha
    obtain ⟨U,hU,hgd⟩ := (G a).exists_germ_derivative
    let W := min R (min S U)
    have hW : 0<W := lt_min hR (lt_min hS hU)
    have hder : (F a).derivativeSeries.eval =ᶠ[𝓝[>] (0:ℝ)] (G a).derivativeSeries.eval := by
      filter_upwards [eventually_pos_lt W hW] with t ht
      have htR := ht.2.trans_le (min_le_left _ _)
      have htS := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have htU := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have he : (fun s=>P (a,s)) =ᶠ[𝓝 t] (G a).eval := by
        filter_upwards [isOpen_Ioo.mem_nhds (show t∈Set.Ioo 0 R from ⟨ht.1,htR⟩)] with s hs
        exact (hge s hs.1 hs.2).symm
      exact ((hpd t ht.1 htS).congr_of_eventuallyEq he.symm).unique (hgd t ⟨ht.1,htU⟩)
    have hL := (hF a ha).trans (hG a ha).symm
    have he := (F a).derivativeSeries.coeff_eq_of_eventually_eval_eq (G a).derivativeSeries
      (by simp [LaurentLogSeries.derivativeSeries,hL]) hder
    have h0 (n k : ℕ) : ((F a).difference (G a)).derivativeCoeff n k=0 := by
      have h := he n k
      change (F a).derivativeCoeff n k=(G a).derivativeCoeff n k at h
      simp only [LaurentLogSeries.derivativeCoeff,hL] at h
      simp only [LaurentLogSeries.derivativeCoeff,LaurentLogSeries.difference,smul_sub,sub_add_sub_comm,hL]
      exact sub_eq_zero.mpr h
    have hr : ((F a).difference (G a)).resonance=c a := by
      simp [LaurentLogSeries.resonance,LaurentLogSeries.difference,hF a ha,c] <;> split_ifs <;> rfl
    have hEq : ∀ᶠ t in 𝓝[>] (0:ℝ), (F a).eval t=P (a,t)+c a := by
      filter_upwards [(F a).eventually_eval_difference (G a) hL,eventually_pos_lt R hR] with t ht htR
      have hh := ((F a).difference (G a)).evalWithLog_eq_resonance h0 htR.1 (Real.log t)
      change ((F a).difference (G a)).eval t=_ at hh
      rw [ht,hr,hge t htR.1 htR.2] at hh
      exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
    obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEq
    exact ⟨r,hr,fun t ht htr=>h ⟨ht,htr⟩⟩
end MolecularGround
