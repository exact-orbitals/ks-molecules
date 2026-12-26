module
public import MolecularGround.Analysis.PairLaurentPrimitiveGlue
open Filter Topology Metric MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness of the angular slice of an interior section. -/
lemma IsSmoothAnalyticSectionAt.angular_smooth {f : E×ℝ→ℂ} {a : E} {t : ℝ}
    (hf : IsSmoothAnalyticSectionAt f a t) : ContDiffAt ℝ ∞ (fun b=>f (b,t)) a := by
  obtain ⟨N,α,g,hα,hg,he⟩ := hf
  have he' : (fun b=>f (b,t)) =ᶠ[𝓝 a] (fun b=>∑ j,α j b • g j (b,t)) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually he
  apply ContDiffAt.congr_of_eventuallyEq _ he'
  have hs {ι : Type} [DecidableEq ι] (s : Finset ι) (h : ι→E→ℂ)
      (hc : ∀ j∈s,ContDiffAt ℝ ∞ (h j) a) : ContDiffAt ℝ ∞ (fun p=>∑ j∈s,h j p) a := by
    induction s using Finset.induction_on with
    | empty => simp; exact contDiffAt_const
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hc j (Finset.mem_insert_self _ _)).add (ih fun k hk=>hc k (Finset.mem_insert_of_mem hk))
  exact hs _ _ fun j _=>(hα j).smul ((hg j).contDiffAt.comp a (contDiffAt_id.prodMk contDiffAt_const))

/-- Scalar multiplication of a Laurent section, with unchanged powers.
This implementation is kept local to the primitive construction. -/
lemma IsSmoothLaurentSectionAt.primitive_const_smul {f : E×ℝ→ℂ} {a : E} {pmin : ℤ}
    (hf : IsSmoothLaurentSectionAt f a pmin) (c : ℝ) :
    IsSmoothLaurentSectionAt (fun p=>c • f p) a pmin := by
  obtain ⟨G,hG,R,hR,he⟩ := hf
  let H : JointLaurentSection E ℂ a :=
    { G with angular := fun i b=>c*G.angular i b
             angular_smooth := fun i=>contDiffAt_const.mul (G.angular_smooth i) }
  refine ⟨H,hG,R,hR,fun b t hb ht htR=>?_⟩
  change c • f (b,t)=H.eval b t
  rw [he b t hb ht htR]
  unfold JointLaurentSection.eval
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [H,smul_smul,mul_assoc]

/-- The integral from a fixed interior point exists and belongs to the
complete admissible ratio class. Local endpoint primitives are glued to
the same global primitive, including the opposite endpoint and precise
initial lower power. -/
theorem pairAdmissibleRatio_primitive {V : Set E} (hV : IsOpen V)
    {T : ℝ} (hT : 0<T) (f : E×ℝ→ℂ) (pmin : ℤ)
    (hf : IsPairAdmissibleRatio V T f pmin) :
    let P : E×ℝ→ℂ := fun p=>∫ s in T/2..p.2,f (p.1,s)
    IsPairAdmissibleRatio V T P (min (pmin+1) 0) ∧
      ∀ a∈V,∀ t∈Set.Ioo 0 T,HasDerivAt (fun s=>P (a,s)) (f (a,t)) t := by
  let P : E×ℝ→ℂ := fun p=>∫ s in T/2..p.2,f (p.1,s)
  have h0 : T/2∈Set.Ioo 0 T := ⟨by linarith,by linarith⟩
  have hPs : ∀ a∈V,∀ t∈Set.Ioo 0 T,IsSmoothAnalyticSectionAt P a t :=
    smoothAnalyticIntegral_global hV f h0 hf.1
  have hd (a : E) (ha : a∈V) (t : ℝ) (ht : t∈Set.Ioo 0 T) :
      HasDerivAt (fun s=>P (a,s)) (f (a,t)) t := by
    have hc (s : ℝ) (hs : s∈Set.Ioo 0 T) : ContinuousAt (fun v=>f (a,v)) s :=
      (hf.1 a ha s hs).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hsub : Set.uIcc (T/2) t⊆Set.Ioo 0 T := by
      intro z hz
      change min (T/2) t ≤ z ∧ z ≤ max (T/2) t at hz
      exact ⟨(lt_min h0.1 ht.1).trans_le hz.1,hz.2.trans_lt (max_lt h0.2 ht.2)⟩
    have hi : IntervalIntegrable (fun s=>f (a,s)) volume (T/2) t :=
      (show ContinuousOn (fun s=>f (a,s)) (Set.uIcc (T/2) t) from
        fun s hs=>(hc s (hsub hs)).continuousWithinAt).intervalIntegrable
    have hcm : ContinuousOn (fun s=>f (a,s)) (Set.Ioo 0 T) :=
      fun s hs=>(hc s hs).continuousWithinAt
    exact intervalIntegral.integral_hasDerivAt_right hi
      (hcm.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc t ht)
  refine ⟨⟨hPs,?_,?_⟩,hd⟩
  · intro a ha
    exact smoothLaurentPrimitive_glue hV ha hT f P pmin (hf.2.1 a ha) hd
      (fun t ht=>(hPs a ha t ht).angular_smooth)
  · intro a ha
    obtain ⟨N,hN⟩ := hf.2.2 a ha
    let g : E×ℝ→ℂ := fun p=>-T • f (p.1,T*(1-p.2))
    let Q : E×ℝ→ℂ := fun p=>P (p.1,T*(1-p.2))
    have hg : IsSmoothLaurentSectionAt g a N := hN.primitive_const_smul (-T)
    have ht (s : ℝ) (hs : s∈Set.Ioo 0 1) : T*(1-s)∈Set.Ioo 0 T := by
      exact ⟨mul_pos hT (sub_pos.mpr hs.2),by nlinarith [mul_pos hT hs.1]⟩
    have hQ (b : E) (hb : b∈V) (s : ℝ) (hs : s∈Set.Ioo 0 1) :
        HasDerivAt (fun v=>Q (b,v)) (g (b,s)) s := by
      have hpath : HasDerivAt (fun v : ℝ=>T*(1-v)) (-T) s := by
        convert ((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).const_mul T using 1 <;> simp <;> ring
      have hh := (hd b hb (T*(1-s)) (ht s hs)).hasFDerivAt.comp_hasDerivAt s hpath
      change HasDerivAt (fun v=>Q (b,v)) (g (b,s)) s at hh
      exact hh
    exact ⟨min (N+1) 0,smoothLaurentPrimitive_glue hV ha zero_lt_one g Q N hg hQ
      (fun s hs=>(hPs a ha _ (ht s hs)).angular_smooth)⟩
end MolecularGround
