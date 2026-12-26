module
public import MolecularGround.Analysis.PairAdmissibleTags
open Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {m q : ℕ} {mol : Molecule} {D d : ℝ}
variable {V : Set (Config m×Config 1)}
variable {f : (Config m×Config 1)×ℝ→ℝ→ℂ}

lemma pairInnerTag_eq_tagForm (hD : 0<D) (hd : 0<d) (hV : IsOpen V)
    (hV' : V⊆pairNonparallel m) (hf : IsPairAdmissiblePolynomial V (d/D) f 0)
    (h : ℕ) (y : Fin q→R3) (γ : Config 1→ℝ) (j : ℤ)
    {a : Config m×Config 1} (ha : a∈V) {t : ℝ} (ht : t∈Ioo 0 (d/D)) (τ : ℝ) :
    pairInnerTag mol D d h y γ j f (a,t) τ =
      tagForm mol h y γ j (pairCharacteristicInnerLog D d τ t) a.2 (f (a,t) τ)
        (fun e=>pairDirectional D d f (0,EuclideanSpace.single e 1) (a,t) τ)
        (fun e=>pairDirectional D d (pairDirectional D d f (0,EuclideanSpace.single e 1))
          (0,EuclideanSpace.single e 1) (a,t) τ) := by
  have ha' := hV' ha
  have hh : t*(‖a.1‖/‖a.2‖)*(‖a.2‖/‖a.1‖)∈Ioo 0 (d/D) := by
    rwa [show t*(‖a.1‖/‖a.2‖)*(‖a.2‖/‖a.1‖)=t by field_simp [norm_ne_zero_iff.2 ha'.1,norm_ne_zero_iff.2 ha'.2.1]]
  have h6 := hf.fderiv_pairPath hV hV' hD hd
    (l:=pairCharacteristicOuterLog D d τ t-Real.log ‖a.1‖) ha hh
  rw [pairInnerTag,pairInnerPath_eq ha',
    normalizedHigherTag_slice (hasFDerivAt_mk_right a) (contDiff_const.prodMk contDiff_id) (by exact h6.1)]
  simp only [h6.2,hf.fderiv_fderiv_pairPath hV hV' hD hd ha hh,pairPath_self hV' ha,
    ContinuousLinearMap.inr_apply]
  rw [tagForm_smul,smul_smul,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

lemma pairOuterTag_eq_tagForm (hD : 0<D) (hd : 0<d) (hV : IsOpen V)
    (hV' : V⊆pairNonparallel m) (hf : IsPairAdmissiblePolynomial V (d/D) f 0)
    (h : ℕ) (y : Fin q→R3) (γ : Config m→ℝ) (j : ℤ)
    {a : Config m×Config 1} (ha : a∈V) {t : ℝ} (ht : t∈Ioo 0 (d/D)) (τ : ℝ) :
    pairOuterTag mol D d h y γ j f (a,t) τ =
      tagForm mol h y γ j (pairCharacteristicOuterLog D d τ t) a.1 (f (a,t) τ)
        (fun e=>pairDirectional D d f (EuclideanSpace.single e 1,0) (a,t) τ)
        (fun e=>pairDirectional D d (pairDirectional D d f (EuclideanSpace.single e 1,0))
          (EuclideanSpace.single e 1,0) (a,t) τ) := by
  have ha' := hV' ha
  have hh : t*(‖a.1‖/‖a.2‖)*(‖a.2‖/‖a.1‖)∈Ioo 0 (d/D) := by
    rwa [show t*(‖a.1‖/‖a.2‖)*(‖a.2‖/‖a.1‖)=t by field_simp [norm_ne_zero_iff.2 ha'.1,norm_ne_zero_iff.2 ha'.2.1]]
  have h6 := hf.fderiv_pairPath hV hV' hD hd
    (l:=pairCharacteristicOuterLog D d τ t-Real.log ‖a.1‖) ha hh
  unfold pairOuterTag
  rw [normalizedHigherTag_congr (Filter.mem_of_superset
    (isOpen_compl_singleton.mem_nhds ha'.1) fun Y hY=>pairOuterPath_eq ha' t τ hY)]
  rw [normalizedHigherTag_slice (hasFDerivAt_mk_left a) (contDiff_id.prodMk contDiff_const) (by exact h6.1)]
  simp only [h6.2,hf.fderiv_fderiv_pairPath hV hV' hD hd ha hh,pairPath_self hV' ha,
    ContinuousLinearMap.inl_apply]
  rw [tagForm_smul,smul_smul,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

end MolecularGround
