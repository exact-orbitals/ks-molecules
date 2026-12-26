module
public import MolecularGround.Analysis.PairTagPolynomial
open Filter Topology MvPolynomial
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma pairLogDirectional_eval_affine {S : Set E} (hS : IsOpen S) (K : ℕ)
    (p : E→PairLogPolynomial) (hp : PairLogSmooth S p)
    (hK : ∀ x∈S,(p x).totalDegree≤K) (l₀ l : ℝ)
    (L : F→L[ℝ]E) (base : E) (z v : F) (hz : base+L z∈S) :
    fderiv ℝ (fun a=>pairLogEval l₀ l (p (base+L a))) z v =
      pairLogEval l₀ l (pairLogDirectional K (L v) p (base+L z)) := by
  have hsm := pairLogEval_smooth_parameters K p hp hK (fun _=>l₀) (fun _=>l)
    contDiffOn_const contDiffOn_const
  have hd := (hsm.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hL : HasFDerivAt (fun a=>base+L a) L z :=
    L.hasFDerivAt.const_add base
  have h := (hd.hasFDerivAt.comp z hL).fderiv
  change fderiv ℝ ((fun y=>pairLogEval l₀ l (p y)) ∘ (fun a=>base+L a)) z v=_
  rw [h,ContinuousLinearMap.comp_apply]
  exact (pairLogDirectional_eval hS K p hp hK l₀ l (L v) hz).symm

lemma pairLogDirectional_twice_eval_affine {S : Set E} (hS : IsOpen S) (K : ℕ)
    (p : E→PairLogPolynomial) (hp : PairLogSmooth S p)
    (hK : ∀ x∈S,(p x).totalDegree≤K) (l₀ l : ℝ)
    (L : F→L[ℝ]E) (base : E) (z v : F) (hz : base+L z∈S) :
    fderiv ℝ (fun a=>fderiv ℝ (fun b=>pairLogEval l₀ l (p (base+L b))) a v) z v =
      pairLogEval l₀ l (pairLogWord K [L v,L v] p (base+L z)) := by
  have hopen : IsOpen ((fun a : F=>base+L a) ⁻¹' S) := hS.preimage (continuous_const.add L.continuous)
  have he : (fun a=>fderiv ℝ (fun b=>pairLogEval l₀ l (p (base+L b))) a v)=ᶠ[𝓝 z]
    fun a=>pairLogEval l₀ l (pairLogDirectional K (L v) p (base+L a)) := by
    filter_upwards [hopen.mem_nhds hz] with a ha
    exact pairLogDirectional_eval_affine hS K p hp hK l₀ l L base a v ha
  rw [he.fderiv_eq]
  exact pairLogDirectional_eval_affine hS K _ (pairLogDirectional_smooth hS K (L v) hp hK)
    (fun x hx=>pairLogDirectional_degree hS K (L v) p hK hx) l₀ l L base z v hz

/-- Exact scalar evaluation of the tag differential polynomial at an
affine coordinate restriction, with a unit tag. The multipole part is
separate and remains the weighted spectator product. -/
theorem pairTagDifferentialPoly_eval_affine {k : ℕ} {S : Set E} (hS : IsOpen S)
    (K : ℕ) (c : ℕ→E→PairLogPolynomial) (n : ℕ)
    (hc : PairLogSmooth S (c n)) (hK : ∀ x∈S,(c n x).totalDegree≤K)
    (q : Fin 2) (j : ℕ→ℝ) (γ z : E→ℝ)
    (hγ : ContDiffOn ℝ ∞ γ S) (hz : ContDiffOn ℝ ∞ z S)
    (T : Config k→L[ℝ]E) (base : E) (Y : Config k)
    (hY : base+T Y∈S) (hYn : ‖Y‖=1)
    (hlog : ∀ V,base+T V∈S → z (base+T V)=Real.log ‖V‖)
    (l₀ l : ℝ) :
    let b := fun V : Config k=>pairLogEval (l₀+if q=0 then Real.log ‖V‖ else 0)
      (l+if q=1 then Real.log ‖V‖ else 0) (c n (base+T V))
    let g := fun V : Config k=>seriesLogAmplitude (fun Z=>γ (base+T Z)) (j n)
      (if q=0 then l₀ else l) V
    pairLogEval l₀ l (pairTagDifferentialPoly
      (fun a : Fin k×Fin 3=>T (EuclideanSpace.single a 1)) K c q j γ z n (base+T Y))=
      -(1/2:ℂ)*∑ a : Fin k×Fin 3,
        (partialDeriv a (partialDeriv a b) Y+
          2*((partialDeriv a g Y:ℝ):ℂ)*partialDeriv a b Y+
          (((partialDeriv a (partialDeriv a g) Y:ℝ):ℂ)+((partialDeriv a g Y:ℝ):ℂ)^2)*
            pairLogEval l₀ l (c n (base+T Y))) := by
  dsimp only
  let B := pairFamilyTranslate K c q z n
  let G := pairAmplitudePoly q j γ z n
  -- Smoothness of B follows from its finite grid polynomial expression,
  -- with parameter n fixed. Smoothness of G is immediate from degree one.
  have hcs : PairFamilyGrowth S (fun _=>c n) :=
    PairFamilyGrowth.fixed hS _ K hc hK
  have hB' := pairFamilyTranslate_growth hS K hcs q hz
  obtain ⟨KB,hBs,_,_⟩ := hB'
  have hB : PairLogSmooth S B := by
    exact hBs n
  have hBK (x : E) (hx : x∈S) : (B x).totalDegree≤2*K :=
    pairFamilyTranslate_degree K c q z n x
  have hG' := pairAmplitudePoly_growth hS q (fun _=>j n) γ z (ScalarGeometric.const _) hγ hz
  obtain ⟨KG,hGs,_,_⟩ := hG'
  have hG : PairLogSmooth S G := hGs n
  have hGK (x : E) (hx : x∈S) : (G x).totalDegree≤1 :=
    pairAmplitudePoly_degree q j γ z n x
  let b := fun V : Config k=>pairLogEval (l₀+if q=0 then Real.log ‖V‖ else 0)
      (l+if q=1 then Real.log ‖V‖ else 0) (c n (base+T V))
  let g := fun V : Config k=>seriesLogAmplitude (fun Z=>γ (base+T Z)) (j n)
      (if q=0 then l₀ else l) V
  have hopen : IsOpen ((fun V : Config k=>base+T V) ⁻¹' S) :=
    hS.preimage (continuous_const.add T.continuous)
  have heB : Set.EqOn (fun V=>pairLogEval l₀ l (B (base+T V))) b ((fun V : Config k=>base+T V) ⁻¹' S) := by
    intro V hVS
    have hV := hlog V hVS
    change pairLogEval l₀ l (B (base+T V))=b V
    rw [show pairLogEval l₀ l (B (base+T V)) =
      pairLogEval (l₀+if q=0 then z (base+T V) else 0)
        (l+if q=1 then z (base+T V) else 0) (c n (base+T V)) from
      pairFamilyTranslate_eval K c q z n _ (hK _ hVS) l₀ l]
    simp [b,hV]
  have heG : Set.EqOn (fun V=>pairLogEval l₀ l (G (base+T V))) (fun V=>(g V:ℂ))
      ((fun V : Config k=>base+T V) ⁻¹' S) := by
    intro V hVS
    change pairLogEval l₀ l (pairAmplitudePoly q j γ z n (base+T V))=(g V:ℂ)
    rw [pairAmplitudePoly_eval,hlog V hVS]
    simp [g,seriesLogAmplitude]
    ring
  have hmap : ContDiff ℝ ∞ (fun V : Config k=>base+T V) := contDiff_const.add T.contDiff
  have hγ' : ContDiffOn ℝ ∞ (fun V : Config k=>γ (base+T V)) ((fun V : Config k=>base+T V) ⁻¹' S) :=
    hγ.comp hmap.contDiffOn (fun V hV=>hV)
  have hz' : ContDiffOn ℝ ∞ (fun V : Config k=>z (base+T V)) ((fun V : Config k=>base+T V) ⁻¹' S) :=
    hz.comp hmap.contDiffOn (fun V hV=>hV)
  have hg : ContDiffOn ℝ ∞ g ((fun V : Config k=>base+T V) ⁻¹' S) := by
    have hg0 : ContDiffOn ℝ ∞ (fun V : Config k=>(j n-γ (base+T V))*z (base+T V)-
          (if q=0 then l₀ else l)*γ (base+T V)) ((fun V : Config k=>base+T V) ⁻¹' S) :=
      ((contDiffOn_const.sub hγ').mul hz').sub (contDiffOn_const.mul hγ')
    refine hg0.congr fun V hVS=>?_
    change g V=(j n-γ (base+T V))*z (base+T V)-(if q=0 then l₀ else l)*γ (base+T V)
    rw [hlog V hVS]
    simp [g,seriesLogAmplitude]
    ring
  unfold pairTagDifferentialPoly
  simp only [pairLogEval,map_mul,map_sum,map_add,map_pow,MvPolynomial.eval_C]
  rw [show (-1/2:ℂ)=-(1/2) by ring]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  -- derivative conversion is isolated in the affine lemmas
  have hB1 := pairLogDirectional_eval_affine hS (2*K) B hB hBK l₀ l T base Y (EuclideanSpace.single a 1) hY
  have hB2 := pairLogDirectional_twice_eval_affine hS (2*K) B hB hBK l₀ l T base Y (EuclideanSpace.single a 1) hY
  have hG1 := pairLogDirectional_eval_affine hS 1 G hG hGK l₀ l T base Y (EuclideanSpace.single a 1) hY
  have hG2 := pairLogDirectional_twice_eval_affine hS 1 G hG hGK l₀ l T base Y (EuclideanSpace.single a 1) hY
  have hBnear : (fun V=>pairLogEval l₀ l (B (base+T V)))=ᶠ[𝓝 Y] b := by
    filter_upwards [hopen.mem_nhds hY] with V hV using heB hV
  have hBnear1 : (fun V=>fderiv ℝ (fun W=>pairLogEval l₀ l (B (base+T W))) V (EuclideanSpace.single a 1))=ᶠ[𝓝 Y]
      partialDeriv a b := by
    filter_upwards [hopen.mem_nhds hY] with V hV
    have hh : (fun W=>pairLogEval l₀ l (B (base+T W)))=ᶠ[𝓝 V] b := by
      filter_upwards [hopen.mem_nhds hV] with W hW using heB hW
    rw [hh.fderiv_eq]
    rfl
  have hGnear1 : (fun V=>fderiv ℝ (fun W=>pairLogEval l₀ l (G (base+T W))) V (EuclideanSpace.single a 1))=ᶠ[𝓝 Y]
      fun V=>((partialDeriv a g V:ℝ):ℂ) := by
    filter_upwards [hopen.mem_nhds hY] with V hV
    have hh : (fun W=>pairLogEval l₀ l (G (base+T W)))=ᶠ[𝓝 V] (fun W=>(g W:ℂ)) := by
      filter_upwards [hopen.mem_nhds hV] with W hW using heG hW
    rw [hh.fderiv_eq]
    have hd := (hg.contDiffAt (hopen.mem_nhds hV)).differentiableAt (by simp)
    change fderiv ℝ (Complex.ofRealCLM ∘ g) V (EuclideanSpace.single a 1)=_
    rw [((Complex.ofRealCLM.hasFDerivAt).comp V hd.hasFDerivAt).fderiv]
    rfl
  have hGd := ((contDiffOn_partialDeriv hopen hg a).contDiffAt (hopen.mem_nhds hY)).differentiableAt (by simp)
  have hGcast : fderiv ℝ (fun V=>((partialDeriv a g V:ℝ):ℂ)) Y (EuclideanSpace.single a 1)=
      ((partialDeriv a (partialDeriv a g) Y:ℝ):ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ partialDeriv a g) Y (EuclideanSpace.single a 1)=_
    rw [((Complex.ofRealCLM.hasFDerivAt).comp Y hGd.hasFDerivAt).fderiv]
    rfl
  rw [hBnear.fderiv_eq] at hB1
  rw [hBnear1.fderiv_eq] at hB2
  rw [hGnear1.fderiv_eq,hGcast] at hG2
  have hBG := hGnear1.eq_of_nhds
  rw [hG1] at hBG
  change pairLogEval l₀ l (pairLogWord (2*K) [T (EuclideanSpace.single a 1),T (EuclideanSpace.single a 1)] B (base+T Y))+
      2*pairLogEval l₀ l (pairLogDirectional 1 (T (EuclideanSpace.single a 1)) G (base+T Y))*
        pairLogEval l₀ l (pairLogDirectional (2*K) (T (EuclideanSpace.single a 1)) B (base+T Y))+
      (pairLogEval l₀ l (pairLogWord 1 [T (EuclideanSpace.single a 1),T (EuclideanSpace.single a 1)] G (base+T Y))+
        pairLogEval l₀ l (pairLogDirectional 1 (T (EuclideanSpace.single a 1)) G (base+T Y))^2)*
        pairLogEval l₀ l (c n (base+T Y)) =
      partialDeriv a (partialDeriv a b) Y+2*((partialDeriv a g Y:ℝ):ℂ)*partialDeriv a b Y+
      (((partialDeriv a (partialDeriv a g) Y:ℝ):ℂ)+((partialDeriv a g Y:ℝ):ℂ)^2)*
        pairLogEval l₀ l (c n (base+T Y))
  rw [←hB1,←hB2,←hG2,hBG]
  rfl

end MolecularGround
