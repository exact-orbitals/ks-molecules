module
public import MolecularGround.Analysis.PairPhysicalIntegratingFactor
public import MolecularGround.Analysis.PairPhysicalCharacteristicODE
open Filter Topology MeasureTheory
@[expose] public noncomputable section
namespace MolecularGround

/-- The physical integrating factor reduces the projected ODE to
an exact scalar primitive equation. -/
theorem pairPhysicalPrimitive_hasDerivAt {m : ℕ} {D d l r : ℝ}
    (hD : 0<D) (hd : 0<d) (h0 : (0:ℝ)∈Set.Ioo l r) (hT : d/D∈Set.Ioo l r)
    (a : Config m × Config 1)
    (hTube : ∀ s∈Set.Ioo l r,(a,s)∈pairCrossNormalizedDomain m)
    (j i : ℕ) {t : ℝ} (ht : 0<t) (ht' : t<d/D)
    {B : ℝ→ℂ} {v G : ℂ} (hB : HasDerivAt B v t)
    (hEq : let Q := pairCrossCoulomb (pairUnit a.1) (pairUnit a.2)
      ((d-D*t)*t) • v+(t*(Q t-Q 0)-D*t*j-d*i) • B t=G) :
    HasDerivAt (fun s=>B s/(pairPhysicalFactor D d j i a s:ℂ))
      (G/(((d-D*t)*t*pairPhysicalFactor D d j i a t:ℝ):ℂ)) t := by
  let Q := pairCrossCoulomb (pairUnit a.1) (pairUnit a.2)
  let F := pairPhysicalFactor D d j i a
  let c := t*(Q t-Q 0)-D*t*j-d*i
  have hF : HasDerivAt F (-c/((d-D*t)*t)*F t) t :=
    pairPhysicalFactor_hasDerivAt hD hd h0 hT a hTube j i ht ht'
  have hFn : F t≠0 := (pairPhysicalFactor_pos hD hd j i a ht ht').ne'
  have hden : (d-D*t)*t≠0 := by
    apply mul_ne_zero _ ht.ne'
    have h := (lt_div_iff₀ hD).1 ht'
    linarith
  have hFc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hF
  have hh := hB.div hFc (by simpa using hFn)
  convert hh using 1
  · funext s; rfl
  change G/(((d-D*t)*t*F t:ℝ):ℂ)=_
  change ((d-D*t)*t) • v+c • B t=G at hEq
  rw [←hEq]
  simp only [Function.comp_apply,Complex.ofRealCLM_apply,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div]
  have hd' : ((d-D*t:ℝ):ℂ)≠0 := by
    exact_mod_cast (show d-D*t≠0 from fun h=>hden (by rw [h,zero_mul]))
  have ht' : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  have hFn' : (F t:ℂ)≠0 := by exact_mod_cast hFn
  field_simp [hd',ht',hFn']
  <;> ring

end MolecularGround
