module

public import MolecularGround.Fractional.TrimerAtomicDifferential
public import MolecularGround.Fractional.TrimerProductInteraction
public import MolecularGround.Statements.Removal

/-! Coordinate differentiation of separated atom products. -/

open MeasureTheory Filter Real
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicProfile

variable {D R K : ℝ} {n : ℕ} (g : EquilateralTrimer D)
  (T : AtomicTrial R K) (a : Fin (n+1) → Fin 3)

lemma siteProduct_test : IsTest (siteProduct g T a) := by
  let b := fun i => T.site (g.position (a i))
  have ht i : IsTest (b i) := (T.translated_test _).clm Complex.ofRealCLM
  constructor
  · unfold siteProduct cellProbe
    exact contDiff_prod (f := fun i x => b i (pos x i)) fun i _ =>
      (ht _).smooth.comp (posL i).contDiff
  · let assemble (y : Fin (n+1) → R3) : Config (n+1) := WithLp.toLp 2 (fun p => y p.1 p.2)
    have hc : Continuous assemble := by unfold assemble; fun_prop
    have hk := isCompact_univ_pi (s := fun i => tsupport (b i)) (fun i => (ht i).compact)
    refine HasCompactSupport.of_support_subset_isCompact (hk.image hc) fun x hx => ?_
    refine ⟨pos x, fun i _ => subset_tsupport _ ?_, rfl⟩
    intro h
    apply hx
    unfold siteProduct cellProbe
    exact Finset.prod_eq_zero (Finset.mem_univ i) h

lemma laplacian_translate (z x : R3) : Δ (T.translate z) x = Δ T.u (x-z) := by
  have h (i : Fin 3) (f : R3 → ℝ) : partialDeriv i (fun y => f (y-z)) = fun y => partialDeriv i f (y-z) := by
    ext y
    simp [partialDeriv,sub_eq_add_neg,fderiv_comp_add_right]
  rw [laplacian_eq_sum_partialDeriv (T.translated_test z).smooth,
    laplacian_eq_sum_partialDeriv T.test.smooth]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold AtomicTrial.translate
  rw [h,h]

def replaced (j : Fin (n+1)) (f : R3 → ℂ) :=
  cellProbe (fun i => if i = j then f else T.site (g.position (a i)))

def spectator (j : Fin (n+1)) :=
  cellProbe (fun i => T.site (g.position (a (oneLeaves j (.inr i)))))

lemma replace_slot (j : Fin (n+1)) (f : R3 → ℂ) (z : Config n) (x : R3) :
    replaced g T a j f (sectorSlotJoin j (x,z)) = f x * spectator g T a j z := by
  have he (i) : oneLeaves j (.inr i) ≠ j := by
    intro h
    exact Sum.inr_ne_inl ((oneLeaves j).injective (h.trans (oneLeaves_inl j 0).symm))
  unfold replaced spectator cellProbe
  rw [← Equiv.prod_comp (oneLeaves j),Fintype.prod_sum_type]
  simp only [oneLeaves_inl,Fintype.prod_unique,pos_sectorSlotJoin,ite_true]
  simp only [he,ite_false,sectorSlotJoin,Division.pos_join_inr]

lemma product_slot (j : Fin (n+1)) (z : Config n) (x : R3) :
    siteProduct g T a (sectorSlotJoin j (x,z)) =
      T.translate (g.position (a j)) x • spectator g T a j z := by
  unfold siteProduct spectator cellProbe
  rw [← Equiv.prod_comp (oneLeaves j),Fintype.prod_sum_type]
  simp only [oneLeaves_inl,Fintype.prod_unique,pos_sectorSlotJoin]
  simp only [sectorSlotJoin,Division.pos_join_inr,AtomicTrial.site,Complex.real_smul]

def atomicTerm (j : Fin (n+1)) :=
  replaced g T a j (fun x => (defect T.u (x-g.position (a j)) : ℂ))

lemma slot_laplacian (j : Fin (n+1)) (y : Config (n+1)) :
    atomicTerm g T a j y = -(∑ i, partialDeriv (j,i) (partialDeriv (j,i)
      (siteProduct g T a)) y) + (1 - 2/dist (pos y j) (g.position (a j))) • siteProduct g T a y := by
  have he : ∃ x z, y = sectorSlotJoin j (x,z) :=
    ⟨oneConfig.symm ((oneLeaves j).leaving y),(oneLeaves j).staying y,by
      rw [sectorSlotJoin,oneConfig.apply_symm_apply,Division.join_leaving_staying]⟩
  obtain ⟨x,z,rfl⟩ := he
  let u := siteProduct g T a
  have hu : ContDiff ℝ ∞ u := (siteProduct_test g T a).smooth
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (spectator g T a j z)
  let f := T.translate (g.position (a j))
  have hf : ContDiff ℝ ∞ f := (T.translated_test _).smooth
  have h : (∑ i, partialDeriv (j,i) (partialDeriv (j,i) u) (sectorSlotJoin j (x,z))) =
      Δ T.u (x-g.position (a j)) • spectator g T a j z := by
    have hh : (fun t => u (sectorSlotJoin j (t,z))) = L ∘ f :=
      funext (product_slot g T a j z)
    rw [← laplacian_translate]
    change _ = (L ∘ Δ f) x
    rw [← (hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.laplacian_CLM_comp_left,← hh,
      laplacian_eq_sum_partialDeriv (show ContDiff ℝ ∞ (fun t => u (sectorSlotJoin j (t,z))) from hu.comp (contDiff_sectorSlotSlice j z))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha := funext (partialDeriv_sectorSlotSlice hu j z i)
    rw [ha,partialDeriv_sectorSlotSlice (contDiff_partialDeriv hu _) j z i x]
  unfold u at h
  rw [atomicTerm,replace_slot,h,product_slot,pos_sectorSlotJoin,dist_eq_norm]
  simp only [defect,AtomicTrial.translate,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_mul]
  ring

def referenceEnergy (D : ℝ) (n : ℕ) := -(n:ℝ)/2 - 3/D

lemma shift_decomposition (y : Config (n+1)) :
    g.molecule.shifted (referenceEnergy D (n+1)) (siteProduct g T a) (Δ (siteProduct g T a)) y =
      (1/2 : ℝ) • (∑ j, atomicTerm g T a j y) +
      staticDefect g a y • siteProduct g T a y := by
  simp_rw [slot_laplacian]
  rw [Molecule.shifted,laplacian_eq_sum_partialDeriv (siteProduct_test g T a).smooth,
    Fintype.sum_prod_type,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.sum_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    staticDefect,referenceEnergy]
  have h : ∑ j, 2/dist (pos y j) (g.position (a j)) =
      2*∑ j, 1/dist (pos y j) (g.position (a j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [h]
  module

lemma atomicTerm_sq (j : Fin (n+1)) (hi : Integrable (fun x => defect T.u x ^ 2)) :
    Integrable (fun y => ‖atomicTerm g T a j y‖^2) ∧
    (∫ y, ‖atomicTerm g T a j y‖^2) = ∫ x, defect T.u x ^ 2 := by
  let z := g.position (a j)
  let f : Fin (n+1) → R3 → ℂ := fun i =>
    if i = j then fun x => (defect T.u (x-z) : ℂ) else T.site (g.position (a i))
  have h (i) : Integrable (fun y => ‖f i y‖^2) := by
    by_cases hij : i = j
    · subst i
      simpa only [f,ite_true,Complex.norm_real,Real.norm_eq_abs,sq_abs,
        Function.comp_def,sub_eq_add_neg] using
        (measurePreserving_add_right volume (-z)).integrable_comp_of_integrable hi
    simpa only [f,ite_eq_right hij] using (T.site_mem (g.position (a i))).norm.integrable_sq
  have he (y : Config (n+1)) : ‖atomicTerm g T a j y‖^2 = ∏ i, ‖f i (pos y i)‖^2 := by
    change ‖∏ i, f i (pos y i)‖^2 = _
    rw [norm_prod,Finset.prod_pow]
  simp_rw [he]
  rw [integral_pos_prod (fun i y => ‖f i y‖^2)]
  refine ⟨integrable_pos_prod h,?_⟩
  rw [Finset.prod_eq_single j]
  · simpa only [f,ite_true,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      integral_sub_right_eq_self (fun x => defect T.u x ^ 2) z
  · intro i _ hij
    simpa only [f,ite_eq_right hij] using T.site_norm (g.position (a i))
  · simp

lemma shift_sq (y : Config (n+1)) :
    ‖g.molecule.shifted (referenceEnergy D (n+1)) (siteProduct g T a) (Δ (siteProduct g T a)) y‖^2 ≤
      (n+1:ℝ) * (∑ j, ‖atomicTerm g T a j y‖^2) +
      2*‖staticDefect g a y • siteProduct g T a y‖^2 := by
  rw [shift_decomposition]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (1:ℝ)/2)]
  let u := fun j => atomicTerm g T a j y
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (n+1) => (1:ℝ))
    (fun i => ‖u i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] at h
  have hh := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ u) 2).trans h
  unfold u at hh
  nlinarith [sq_nonneg (1/2 * ‖∑ j, atomicTerm g T a j y‖ -
    ‖staticDefect g a y • siteProduct g T a y‖)]

def residualConstant (A : ℝ) (n : ℕ) :=
  (n:ℝ)^2*A + 2*96^2*(8*π)^n

theorem Accurate.product_residual {A : ℝ} {S : AtomicTrial (D/8) K}
    (hS : Accurate S A) (hd : 0 < D) (hn : n+1 = 2 ∨ n+1 = 3) (ha : Function.Injective a) :
    MemLp (g.molecule.shifted (referenceEnergy D (n+1))
      (siteProduct g S a) (Δ (siteProduct g S a))) 2 volume ∧
    (∫ y, ‖g.molecule.shifted (referenceEnergy D (n+1))
      (siteProduct g S a) (Δ (siteProduct g S a)) y‖^2) ≤ residualConstant A (n+1)/D^4 := by
  obtain ⟨_,hu,_,hi,he⟩ := hS
  obtain ⟨hs,hb⟩ := static_residual g S hu hd (by linarith) hn a ha
  have hm := (siteProduct_test g S a).hasH2Laplacian_of_compact.memLp_shifted
    (mol := g.molecule) (E := referenceEnergy D (n+1))
  refine ⟨hm,?_⟩
  have hi' := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hs' := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs
  have hh (j) := (atomicTerm_sq g S a j hi).1
  have hsum := (integrable_finsetSum Finset.univ fun j _ => hh j).const_mul (n+1 : ℝ)
  refine (integral_mono hi' (hsum.add (hs'.const_mul 2)) (shift_sq g S a)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hsum (hs'.const_mul 2),integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun j _ => hh j)]
  simp_rw [fun j => (atomicTerm_sq g S a j hi).2]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity)) (by positivity)) (mul_le_mul_of_nonneg_left hb (by norm_num))).trans_eq ?_
  unfold residualConstant
  push_cast
  ring

end MolecularGround.Fractional.Trimer.AtomicProfile
