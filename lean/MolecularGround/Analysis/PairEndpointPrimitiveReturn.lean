module
public import MolecularGround.Analysis.PairJointTauCorrection
public import MolecularGround.Analysis.PairReducedPrimitiveDerivative
open Filter Topology Metric Set Polynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m : ℕ}
local notation "𝓐" => Config m×Config 1

lemma reducedFactor_pos {D d : ℝ} (hD : 0<D) (hd : 0<d) (r i : ℕ) (a : 𝓐)
    {t : ℝ} (ht : t∈Ioo 0 (d/D)) : 0 < pairReducedFactor D d r i (a,t) := by
  unfold pairReducedFactor
  exact mul_pos (mul_pos (pow_pos ht.1 _) (zpow_pos (sub_pos.2 ((div_lt_one (div_pos hd hD)).2 ht.2)) _))
    (pairPhaseRegularUnit_pos D d a t)


lemma reducedFactor_contDiffAt {D d : ℝ} (hD : 0<D) (hd : 0<d) (r i : ℕ)
    {V : Set 𝓐} (hV' : V⊆pairNonparallel m) {a : 𝓐} (ha : a∈V)
    {t : ℝ} (ht : t∈Ioo 0 (d/D)) :
    ContDiffAt ℝ ∞ (fun b=>pairReducedFactor D d r i (b,t)) a := by
  obtain ⟨N,α,g,hα,hg,he⟩ := (pairReducedFactor_admissible hD hd r i hV').1 a ha t ht
  have hsm : ContDiffAt ℝ ∞ (pairReducedFactor D d r i) (a,t) :=
    .congr_of_eventuallyEq (.sum fun j _=>((hα j).comp (a,t) contDiffAt_fst).smul (hg j).contDiffAt) he
  exact hsm.comp a (contDiffAt_id.prodMk contDiffAt_const)

lemma shifted_angular_smooth {a₀ : Config m × Config 1} (G : PairEndpointExpression 𝓐 a₀) (lam : ℝ) :
    ∃ R>0,∀ u,0<u → u<R → ∀ τ,ContDiffAt ℝ ∞ (fun b=>G.shifted lam (b,u) τ) a₀ := by
  have hA : ∀ᶠ u in 𝓝 (0:ℝ),∀ j : Fin G.size,AnalyticAt ℝ (G.analytic j) (a₀,u) :=
    eventually_all.2 fun j=>(continuous_const.prodMk continuous_id).continuousAt.eventually
      (G.analytic_at j).eventually_analyticAt
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff_ball.1 hA
  refine ⟨R,hR,fun u hu huR τ=>?_⟩
  have ha := h u (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hu] using huR)
  unfold shifted eval
  apply ContDiffAt.sum
  intro j _
  change ContDiffAt ℝ ∞ (fun b=> (G.angular j b*(u^G.power j*(Real.log u+lam)^G.logPower j*(τ+lam)^G.tauPower j)) • G.analytic j (b,u)) a₀
  exact ((G.angular_smooth j).mul contDiffAt_const).smul ((ha j).contDiffAt.comp a₀
    (contDiffAt_id.prodMk contDiffAt_const))

/-- One uniformly finite characteristic degree controls all local
normalized chart quotients for every fixed translated endpoint log. -/
lemma shifted_tau_polynomial {a₀ : Config m × Config 1} (G : PairEndpointExpression 𝓐 a₀)
    {K : ℕ} (hK : ∀ j,G.tauPower j≤K) (lam : ℝ) (p : 𝓐×ℝ) :
    IsRealPolynomial K (fun τ=>G.shifted lam p τ) := by
  classical
  let Q : Polynomial ℂ := ∑ j : Fin G.size,
    Polynomial.C ((G.angular j p.1*(p.2^G.power j*(Real.log p.2+lam)^G.logPower j)) • G.analytic j p) *
      (Polynomial.X+Polynomial.C (lam:ℂ))^G.tauPower j
  refine ⟨Q,?_,fun x=>?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    apply (Polynomial.natDegree_mul_le_of_le (by simp only [Polynomial.natDegree_C,le_refl] : (Polynomial.C _ : Polynomial ℂ).natDegree ≤ 0) Polynomial.natDegree_pow_le).trans
    have h1 : (Polynomial.X+Polynomial.C (lam:ℂ)).natDegree≤1 := by
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have h2 := Nat.mul_le_mul_left (G.tauPower j) h1
    simp only [mul_one] at h2
    simpa using h2.trans (hK j)
  · simp only [Q,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,shifted,eval,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add]
    exact Finset.sum_congr rfl fun j _=>by ring

/-- Given a coherent chart family whose quotient derivative is the
shifted lower source, return the normalized coefficient to the
left endpoint with nonnegative Laurent order. The joint match uses a
finite free-log grid, preserving the local simultaneous shift. -/
theorem exists_primitiveReturn {D d : ℝ} (hD : 0<D) (hd : 0<d)
    (r i : ℕ) {V : Set 𝓐} (hV : IsOpen V) (hV' : V⊆pairNonparallel m)
    (G : ∀ a : 𝓐,PairEndpointExpression 𝓐 a) (K : ℕ)
    (hK : ∀ a∈V,∀ j,(G a).tauPower j≤K) (lam : ℝ)
    (hcoh : ∀ a∈V,∀ᶠ b in 𝓝 a,b∈V → ∃ R>0,∀ u,0<u → u<R → ∀ τ,
      (G b).shifted lam (b,u) τ=(G a).shifted lam (b,u) τ)
    (S : 𝓐×ℝ→ℝ→ℂ) (hS : IsPairAdmissiblePolynomial V (d/D) S 0)
    (hder : ∀ a∈V,∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a,0),∀ τ,
      HasDerivAt (fun u=>(G a).shifted lam (p.1,u) τ/
        (pairReducedFactor D d r i (p.1,d/D*(1-u)):ℂ))
        ((-(d/D):ℝ) • (pairReducedPrimitiveWeight D d r i (p.1,d/D*(1-p.2)) •
          S (p.1,d/D*(1-p.2)) τ)) p.2) :
    ∃ F : 𝓐×ℝ→ℝ→ℂ,IsPairAdmissiblePolynomial V (d/D) F 0 ∧
      ∀ a∈V,∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a,0),∀ τ,
        F (p.1,d/D*(1-p.2)) τ=(G a).shifted lam p τ := by
  let T := d/D
  have hT : 0<T := div_pos hd hD
  let W := fun p τ=>pairReducedPrimitiveWeight D d r i p • S p τ
  have hW : IsPairAdmissiblePolynomial V T W (-(i+1:ℕ):ℤ) := by
    simpa only [add_zero,W] using
      (IsPairAdmissiblePolynomial.of_ratio (pairReducedPrimitiveWeight_admissible hD hd r i hV')).smul hS
  obtain ⟨P,hP,hPd⟩ := pairAdmissiblePolynomial_primitive hV hT W _ hW
  have hP' : IsPairAdmissiblePolynomial V T P (-(i:ℤ)) := by
    have he : min ((-(i+1:ℕ):ℤ)+1) 0=-(i:ℤ) := by omega
    rwa [he] at hP
  let B := fun (a : 𝓐) (p : 𝓐×ℝ) τ=>(G a).shifted lam p τ/(pairReducedFactor D d r i (p.1,T*(1-p.2)):ℂ)
  let P₀ := fun (p : 𝓐×ℝ) τ=>P (p.1,T*(1-p.2)) τ
  have hstep {u : ℝ} (hu : u∈Ioo 0 (1:ℝ)) : T*(1-u)∈Ioo 0 T :=
    ⟨mul_pos hT (sub_pos.2 hu.2),by nlinarith [mul_pos hT hu.1]⟩
  have hcorr (τ : ℝ) : ∃ c : 𝓐→ℂ,ContDiffOn ℝ ∞ c V ∧
      ∀ a∈V,∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a,0),B a p τ=P₀ p τ+c p.1 := by
    apply exists_jointChartPrimitiveCorrection hV (T:=1) zero_lt_one
      (fun p=>P₀ p τ) (fun a p=>B a p τ)
    · intro a ha u hu
      have h := (hP'.contDiffAt_uncurry hV ha (hstep hu) τ).1
      exact h.comp a ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
    · intro a ha
      obtain ⟨R,hR,hG⟩ := (G a).shifted_angular_smooth lam
      refine ⟨min R 1,lt_min hR zero_lt_one,fun u hu huR=>?_⟩
      have ht := hstep ⟨hu,huR.trans_le (min_le_right _ _)⟩
      have h := reducedFactor_contDiffAt hD hd r i hV' ha ht
      have hf := h.inv (reducedFactor_pos hD hd r i a ht).ne'
      have hh := hf.smul (hG u hu (huR.trans_le (min_le_left _ _)) τ)
      convert hh using 1
      funext b
      change (G a).shifted lam (b,u) τ/(pairReducedFactor D d r i (b,T*(1-u)):ℂ)=
        ((pairReducedFactor D d r i (b,T*(1-u)))⁻¹:ℝ) • (G a).shifted lam (b,u) τ
      simp only [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
    · intro a ha
      have h := hder a ha
      rw [eventually_nhdsWithin_iff] at h
      obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff_ball.1 h
      refine ⟨R,hR,fun b u hb hbV hu huR hu1=>?_⟩
      have ht := hstep ⟨hu,hu1⟩
      have hB := h (b,u) (by
        rw [Metric.mem_ball,dist_eq_norm,Prod.mk_sub_mk,sub_zero,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hu]
        exact max_lt hb huR) hu τ
      have hdu : HasDerivAt (fun u=>T*(1-u)) (-T) u := by
        convert (hasDerivAt_const u T).sub ((hasDerivAt_id u).const_mul T) using 1
        · funext x; simp [id_eq];ring
        · ring
      have hpr := (hPd b hbV _ ht τ).1.scomp u hdu
      have hpr' : HasDerivAt (fun u=>P (b,T*(1-u)) τ) ((-T) • W (b,T*(1-u)) τ) u := hpr
      exact (hB.sub hpr').congr_deriv (by simp [T,W])
    · intro a ha
      filter_upwards [hcoh a ha] with b hb hbV
      obtain ⟨R,hR,h⟩ := hb hbV
      exact ⟨R,hR,fun u hu huR=>by simp [B,h u hu huR τ]⟩
  obtain ⟨J,hJ⟩ := pairAdmissiblePolynomial_tauPolynomial hP'
  have hBp (a : 𝓐) (ha : a∈V) : ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a,0),IsRealPolynomial K (B a p) :=
    .of_forall fun p=>by
      simpa only [B,div_eq_mul_inv] using ((G a).shifted_tau_polynomial (hK a ha) lam p).mul_const
        ((pairReducedFactor D d r i (p.1,T*(1-p.2)):ℂ)⁻¹)
  have hPp (a : 𝓐) (ha : a∈V) : ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a,0),IsRealPolynomial J (P₀ p) := by
    have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a,0),p.1∈V ∧ p.2<1 :=
      nhdsWithin_le_nhds (((hV.preimage continuous_fst).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨ha,by norm_num⟩)
    filter_upwards [hn,self_mem_nhdsWithin] with p hp hp0
    exact hJ _ hp.1 _ (hstep ⟨hp0,hp.2⟩)
  obtain ⟨g,hgs,hge⟩ := exists_jointTauGridCorrection B P₀ K J hBp hPp hcorr
  let C := fun (p : 𝓐×ℝ) (τ : ℝ)=>∑ k,τ^k.val • g k p.1
  have hC : IsPairAdmissiblePolynomial V T C 0 :=
    IsPairAdmissiblePolynomial.of_fintype (n:=fun k : Fin (max K J+1)=>k.val)
      (fun k=>pairAngularConstant_admissible hV hT _ (hgs k)) (fun _ _ _ _ _=>rfl)
  let F := fun (p : 𝓐×ℝ) τ=>pairReducedFactor D d r i p • (P p τ+C p τ)
  have hF : IsPairAdmissiblePolynomial V T F 0 := by
    have h := (IsPairAdmissiblePolynomial.of_ratio (pairReducedFactor_admissible hD hd r i hV')).smul
      (hP'.add (hC.mono (by omega)))
    simpa only [add_neg_cancel,F] using h
  refine ⟨F,hF,fun a ha=>?_⟩
  have hn : ∀ᶠ p : 𝓐×ℝ in 𝓝[{p | 0<p.2}] (a,0),p.2<1 :=
    nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)))
  filter_upwards [hge a ha,hn,self_mem_nhdsWithin] with p hp hp1 hp0 τ
  have ht := hstep ⟨hp0,hp1⟩
  have hh := hp τ
  change (G a).shifted lam p τ/(pairReducedFactor D d r i (p.1,T*(1-p.2)):ℂ)=
    P (p.1,T*(1-p.2)) τ+C (p.1,T*(1-p.2)) τ at hh
  unfold F
  rw [←hh,Complex.real_smul]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (reducedFactor_pos hD hd r i p.1 ht).ne')

end MolecularGround.PairEndpointExpression
