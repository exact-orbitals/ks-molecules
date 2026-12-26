module
public import MolecularGround.Analysis.PairTagPolynomialPhysical
public import MolecularGround.Analysis.PairGrowthRepresentation
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single higher tag term on one spectator coordinate
has a fixed weighted representation. The only weight loss is polynomial
multiplication by the exact separated multipole. -/
theorem normalizedHigherTag_growth_representation {k : ℕ} {S : Set E}
    (hS : IsOpen S) {C : Set (Config k)} (hC : IsDirectionCone C) (hk : 1 ≤ k)
    (Q : E→L[ℝ]Config k) (T : Config k→L[ℝ]E)
    (hQT : ∀ V,Q (T V)=V) (hQ : Set.MapsTo Q S C)
    (u : E→E) (hu : Set.MapsTo u S S)
    (hunorm : ∀ x∈S,‖Q (u x)‖=1)
    (hugrowth : ∀ f : ℕ→E→PairLogPolynomial,PairFamilyGrowth S f →
      PairFamilyGrowth S (fun n x=>f n (u x)))
    (mol : Molecule) (p : ℕ) (hp : 2≤p)
    (γ : Config k→ℝ) (hγ : ContDiffOn ℝ ∞ γ C)
    (q : Fin 2) (J : ℕ→ℤ) (hJ : ScalarGeometric (fun n=>((J n:ℝ):ℂ)))
    (c : ℕ→E→PairLogPolynomial) (hc : PairFamilyGrowth S c)
    {t ε : ℝ} (hε : 0<ε) (w : R3→ℂ) (hw : HasWeight (t+ε) w) :
    GrowthRepresentation S t
      (fun n l₀ l x y=>
        normalizedHigherTag mol p (pos (oneConfig y)) γ (J n) (if q=0 then l₀ else l)
          (fun r V=>pairLogEval (if q=0 then r else l₀) (if q=1 then r else l)
            (c n (u x-T (Q (u x))+T V))) (Q (u x))*w y) := by
  classical
  have hc' := hc
  obtain ⟨K,hcs,hK,_⟩ := hc'
  let γ' : E→ℝ := γ ∘ Q
  let z' : E→ℝ := fun x=>Real.log ‖Q x‖
  have hγ' : ContDiffOn ℝ ∞ γ' S := hγ.comp Q.contDiff.contDiffOn hQ
  have hz' : ContDiffOn ℝ ∞ z' S :=
    (hC.isOpenCone hk).contDiffOn_log_norm.comp Q.contDiff.contDiffOn hQ
  let j : ℕ→ℝ := fun n=>(J n:ℝ)
  let dpoly := pairTagDifferentialPoly (fun a : Fin k×Fin 3=>T (EuclideanSpace.single a 1))
      K c q j γ' z'
  have hdpoly : PairFamilyGrowth S dpoly :=
    pairTagDifferentialPoly_growth hS _ K hc q j γ' z' hJ hγ' hz'
  obtain ⟨ι,hι,f,g,hf,hg,he⟩ := IsSplit.tagMultipole mol hC (q:=1) (h:=p-1) (by omega)
  let v : ι⊕Unit→R3→ℂ := Sum.elim (fun a y=>g a (oneConfig y)*w y) (fun _=>w)
  let b : ι⊕Unit→ℕ→E→PairLogPolynomial := Sum.elim
    (fun a n x=>MvPolynomial.C (f a (Q (u x)):ℂ)*c n (u x))
    (fun _ n x=>if p=2 then dpoly n (u x) else 0)
  refine ⟨ι⊕Unit,inferInstance,v,b,?_ ,?_ ,?_⟩
  · intro a
    cases a with
    | inl a=>
      obtain ⟨A,r,hA⟩ := (hg a).2
      apply hw.polynomial_mul hε (abs_nonneg A)
        (((hg a).1.comp oneConfig.continuous).aestronglyMeasurable) (p:=r)
      intro y
      refine (hA (oneConfig y)).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    | inr a=>exact hw.mono (by linarith)
  · intro a
    cases a with
    | inl a=>
      have hf' : ContDiffOn ℝ ∞ (fun x=>(f a (Q x):ℂ)) S :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn ((hf a).1.comp Q.contDiff.contDiffOn hQ)
      exact hugrowth _ ((PairFamilyGrowth.C hS (ScalarFamilyGrowth.fixed hS hf')).mul hS hc)
    | inr a=>
      by_cases h : p=2
      · simpa [b,h] using hugrowth _ hdpoly
      · simpa [b,h] using PairFamilyGrowth.constPoly hS 0
  · intro n l₀ l x hx
    exact ae_of_all _ fun y=>by
      let X := u x
      let Y := Q X
      let base := X-T Y
      have hbase : base+T Y=X := sub_add_cancel _ _
      have hbaseQ (V : Config k) : Q (base+T V)=V := by
        simp only [base,Y,map_add,map_sub,hQT,sub_self,zero_add]
      have hX : X∈S := hu hx
      have hY : Y∈C := hQ hX
      have hgamma : (fun V=>γ' (base+T V))=γ := by funext V; simp [γ',hbaseQ]
      have heval := normalizedHigherTag_eval_poly_affine hS K c n (hcs n) (hK n)
        q j γ' z' hγ' hz' T base Y (hbase ▸ hX) (hunorm x hx)
        (fun V _=>by simp [z',hbaseQ]) l₀ l mol p (pos (oneConfig y)) (J n) rfl
      rw [hgamma,hbase] at heval
      change normalizedHigherTag mol p (pos (oneConfig y)) γ (J n) (if q=0 then l₀ else l)
        (fun r V=>pairLogEval (if q=0 then r else l₀) (if q=1 then r else l)
          (c n (base+T V))) Y*w y=_
      have heMp : (mol.tagMultipole (p-1) Y (pos (oneConfig y)):ℂ)=∑ a,f a Y • g a (oneConfig y) := he Y hY (oneConfig y)
      rw [heval,heMp]
      simp only [Fintype.sum_sum_type,b,v,Sum.elim_inl,Sum.elim_inr,
        Fintype.sum_unique, pairLogEval,map_mul,MvPolynomial.eval_C]
      change ((∑ a, f a Y • g a (oneConfig y))*
          (MvPolynomial.eval ![(l₀:ℂ),(l:ℂ)] (c n X))+
          if p=2 then MvPolynomial.eval ![(l₀:ℂ),(l:ℂ)] (dpoly n X) else 0)*w y=_
      simp only [Complex.real_smul,add_mul,Finset.sum_mul]
      by_cases hp2 : p=2 <;> simp [hp2,pairLogEval,X,Y,dpoly]
      all_goals
        congr 1
        funext a
        ring

end MolecularGround
