module
public import MolecularGround.Analysis.PairCoordinates
public import MolecularGround.Analysis.PairWeightedRepresentative
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

lemma weightedH2_zero_cartesian (t : ℝ) : IsWeightedH2 t (fun _ : R3=>(0:ℂ)) := by
  refine ⟨by simp,fun _ _=>0,fun _=>0,⟨⟨MemLp.zero',fun _=>MemLp.zero',fun η hη i=>by simp⟩,
    MemLp.zero',fun η hη=>by simp⟩,by simp⟩

lemma weightedH2_add_cartesian {t : ℝ} {u v : R3→ℂ}
    (hu : IsWeightedH2 t u) (hv : IsWeightedH2 t v) :
    IsWeightedH2 t (fun y=>u y+v y) := by
  obtain ⟨h1,du,lu,h2,h3⟩ := hu
  obtain ⟨h1',dv,lv,h2',h3'⟩ := hv
  refine ⟨?_,_,_,h2.add h2',?_⟩
  · exact (h1.add h1').ae_eq (ae_of_all _ fun y=>(smul_add _ _ _).symm)
  · exact (h3.add h3').ae_eq (ae_of_all _ fun y=>(smul_add _ _ _).symm)

lemma weightedH2_sum_cartesian {t : ℝ} {ι : Type*} (s : Finset ι) {f : ι→R3→ℂ}
    (hf : ∀ j∈s,IsWeightedH2 t (f j)) :
    IsWeightedH2 t (fun y=>∑ j∈s,f j y) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using weightedH2_zero_cartesian t
  | insert j s hj ih=>
    simp only [Finset.sum_insert hj]
    exact weightedH2_add_cartesian (hf j (Finset.mem_insert_self _ _))
      (ih fun k hk=>hf k (Finset.mem_insert_of_mem hk))

/-- Select continuous weighted H² representatives of an
orthonormal L² basis of the span of regular functions. The enclosing
finite weighted span need not itself be regular. -/
theorem exists_regularWeightedCoordinates {N : ℕ} (v : Fin N→R3→ℂ)
    {t : ℝ} (ht : 0≤t) (hv : ∀ a,HasWeight t (v a))
    (s : Set (R3→ℂ))
    (hs : ∀ u∈s,Continuous u ∧ IsWeightedH2 t u ∧ u 0=0 ∧
      u∈aeSpan (Submodule.span ℂ (Set.range v))) :
    ∃ K : ℕ,∃ w : Fin K→R3→ℂ,
      (∀ a,Continuous (w a) ∧ IsWeightedH2 t (w a) ∧ w a 0=0) ∧
      ∀ u∈s,u=fun y=>∑ a,(∫ z,inner ℂ (w a z) (u z)) • w a y := by
  classical
  let W : Submodule ℂ 𝓗 := Submodule.span ℂ (Set.range (fun a=>toWeighted 0 (v a)))
  let V : Submodule ℂ 𝓗 := Submodule.span ℂ (toWeighted 0 '' s)
  have hW : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  letI := hW
  have hVW : V≤W := by
    apply Submodule.span_le.2
    rintro x ⟨u,hu,rfl⟩
    obtain ⟨g,hg,he⟩ := (hs u hu).2.2.2
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hg
    have hue : u=ᵐ[volume] fun y=>∑ a,c a • v a y :=
      he.trans (ae_of_all _ fun y=>by rw [←hc]; simp)
    rw [toWeighted_congr hue,(HasWeight.sum Finset.univ
      (fun a _=>((hv a).mono ht).const_smul (c a))).2]
    refine W.sum_mem fun a _=>?_
    rw [toWeighted_const_smul ((hv a).mono ht)]
    exact W.smul_mem _ (Submodule.subset_span ⟨a,rfl⟩)
  have hV : FiniteDimensional ℂ V :=
    FiniteDimensional.of_injective (Submodule.inclusion hVW) (Submodule.inclusion_injective hVW)
  letI := hV
  have hRep (x : 𝓗) (hx : x∈V) :
      ∃ u : R3→ℂ,Continuous u ∧ IsWeightedH2 t u ∧ u 0=0 ∧ toWeighted 0 u=x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u,hu,rfl⟩ := hx
      exact ⟨u,(hs u hu).1,(hs u hu).2.1,(hs u hu).2.2.1,rfl⟩
    | zero=>
      refine ⟨fun _=>0,continuous_const,weightedH2_zero_cartesian t,rfl,?_⟩
      exact toWeighted_zero
    | add x y hx hy ihx ihy =>
      obtain ⟨u,huc,hu,hu0t,hue⟩ := ihx
      obtain ⟨v,hvc,hv,hv0t,hve⟩ := ihy
      refine ⟨fun y=>u y+v y,huc.add hvc,weightedH2_add_cartesian hu hv,by simp [hu0t,hv0t],?_⟩
      have hu0 : HasWeight 0 u := (show HasWeight t u from hu.1).mono ht
      have hv0 : HasWeight 0 v := (show HasWeight t v from hv.1).mono ht
      rw [toWeighted_add hu0 hv0,hue,hve]
    | smul z x hx ih =>
      obtain ⟨u,huc,hu,hu0t,hue⟩ := ih
      refine ⟨fun y=>z*u y,huc.const_mul z,weightedH2_const_mul_cartesian hu z,by simp [hu0t],?_⟩
      have hu0 : HasWeight 0 u := (show HasWeight t u from hu.1).mono ht
      change toWeighted 0 (fun y=>z • u y)=_
      rw [toWeighted_const_smul hu0,hue]
  let b := stdOrthonormalBasis ℂ V
  choose w hwc hw hw0 hwe using fun a : Fin (Module.finrank ℂ V)=>hRep (b a : 𝓗) (b a).2
  refine ⟨_,w,fun a=>⟨hwc a,hw a,hw0 a⟩,fun u hu=>?_⟩
  have huW : HasWeight 0 u := (show HasWeight t u from (hs u hu).2.1.1).mono ht
  have hwW (a : Fin (Module.finrank ℂ V)) : HasWeight 0 (w a) :=
    (show HasWeight t (w a) from (hw a).1).mono ht
  have huV : toWeighted 0 u ∈ V :=
    Submodule.subset_span ⟨u,hu,rfl⟩
  let c (a : Fin (Module.finrank ℂ V)) := ∫ z,inner ℂ (w a z) (u z)
  have hc (a : Fin (Module.finrank ℂ V)) : c a=inner ℂ (b a : 𝓗) (toWeighted 0 u) := by
    change (∫ z,inner ℂ (w a z) (u z)) = _
    have hinner := inner_toWeighted (t:=0) (u:=w a) (v:=u)
      (by simpa using hwW a) huW
    simpa [hwe a] using hinner.symm
  have h := congrArg Subtype.val (b.sum_repr' ⟨toWeighted 0 u,huV⟩)
  simp only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_inner] at h
  have hsum := HasWeight.sum (t:=0) Finset.univ (fun j _=>(hwW j).const_smul (c j))
  apply ((hs u hu).1.ae_eq_iff_eq volume
    (continuous_finsetSum _ (fun j _=>(hwc j).const_smul (c j)))).1
  apply ae_eq_of_toWeighted_eq huW hsum.1
  rw [hsum.2]
  simp_rw [toWeighted_const_smul (hwW _),hc,hwe]
  exact h.symm

end MolecularGround
