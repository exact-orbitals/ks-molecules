module

public import MolecularGround.Fractional.TrimerProductProjection
public import MolecularGround.Fractional.TrimerAtomicProjection

/-! Uniform coercivity on the scalar three-electron localization cells. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Hydrogen

variable {D R K : ℝ} {f : Config 3 → ℂ}

namespace AtomicTrial

variable (T : AtomicTrial R K)

def site (z : R3) (x : R3) := (T.translate z x : ℂ)

lemma site_mem (z : R3) : MemLp (T.site z) 2 volume :=
  Complex.ofRealCLM.comp_memLp' (T.translated_test z).memLp

lemma site_norm (z : R3) : (∫ x, ‖T.site z x‖^2) = 1 := by
  simpa [site,Real.norm_eq_abs] using T.translated_norm z

private lemma slot_integrable (hf : IsTest f) (z : R3) (j : Fin 3) (s : ℝ) :
    Integrable (sectorSlotDensity (atomicPotential z) s f j) :=
  ((integrable_finsetSum _ fun a _ =>
    (hf.partialDeriv (j, a)).memLp.integrable_norm_pow two_ne_zero).const_mul _).add
      (integrable_sectorSlotPotential ((atomic_locallyIntegrable z).add (locallyIntegrable_const s)) hf j)

lemma site_loss (hf : IsTest f) (z : R3) (j : Fin 3) (hK : 0 ≤ K)
    (hsmall : 8 * (K/R^2) ≤ atomicGap) :
    atomicGap / 4 * loss (T.site z) j f ≤
      ∫ x, sectorSlotDensity (atomicPotential z) (1/2 + 2*(K/R^2)) f j x := by
  let s := 1/2 + 2*(K/R^2)
  have hpot : Integrable (fun x => (atomicPotential z (pos x j) + s) * ‖f x‖^2) :=
    integrable_sectorSlotPotential ((atomic_locallyIntegrable z).add (locallyIntegrable_const s)) hf j
  have hint := slot_integrable hf z j s
  have hm := measurePreserving_sectorSlotJoin j
  have hi := hm.integrable_comp_of_integrable (hf.memLp.integrable_norm_pow two_ne_zero)
  have hd := hm.integrable_comp_of_integrable hint
  have hp := (memLp_sliceOverlap (T.site_mem z) hf.memLp j).integrable_norm_pow two_ne_zero
  rw [loss_eq (T.site_mem z) (T.site_norm z) hf.memLp,
    ← hm.integral_comp (sectorSlotJoin_embedding j) (fun x => ‖f x‖^2)]
  erw [integral_prod_symm _ hi, ← integral_sub hi.integral_prod_right hp,← integral_const_mul,
    integral_sectorSlotDensity_eq_slices j hint]
  refine integral_mono_ae ((hi.integral_prod_right.sub hp).const_mul _) hd.integral_prod_right ?_
  filter_upwards [sectorSlotDensity_slice_ae hf j hpot] with y hy
  refine le_trans ?_ hy.symm.le
  exact near_ground_gap_complex z (isTest_sectorSlotSlice hf j y) (T.translated_test z)
    (T.translated_norm z) ((T.translated_value z).trans_le T.upper) (by positivity) hsmall

def product (g : EquilateralTrimer D) (a : Fin 3 → Fin 3) :=
  cellProbe (fun i => T.site (g.position (a i)))

lemma product_mem (g : EquilateralTrimer D) (a : Fin 3 → Fin 3) :
    MemLp (T.product g a) 2 volume := cellProbe_mem (fun _ => T.site_mem _)

lemma product_support (g : EquilateralTrimer D) (a : Fin 3 → Fin 3) {x : Config 3}
    (hx : T.product g a x ≠ 0) (i : Fin 3) : dist (pos x i) (g.position (a i)) < R := by
  by_contra! h
  rw [dist_eq_norm] at h
  apply hx
  unfold product cellProbe
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [site,translate,T.vanish _ h]

end AtomicTrial

variable (g : EquilateralTrimer D)

lemma slot_sum_le (hf : IsTest f) (v : Fin 3 → R3 → ℝ) (s : Fin 3 → ℝ)
    (hv : ∀ i, LocallyIntegrable (v i) volume) (A : ℝ)
    (hp : ∀ᵐ x : Config 3, f x ≠ 0 → (∑ i, (v i (pos x i) + s i)) ≤
      g.molecule.coulombEnergy x + A) :
    (∑ i, ∫ x, sectorSlotDensity (v i) (s i) f i x) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) + A * ∫ x, ‖f x‖ ^ 2 := by
  have hi (i) : Integrable (sectorSlotDensity (v i) (s i) f i) :=
    ((integrable_finsetSum _ fun a _ =>
      (hf.partialDeriv (i,a)).memLp.integrable_norm_pow two_ne_zero).const_mul _).add
        (integrable_sectorSlotPotential ((hv i).add (locallyIntegrable_const (s i))) hf i)
  have hm := hf.hasH1Gradient
  rw [← integral_finsetSum _ (fun i _ => hi i),energyForm,← integral_const_mul]
  erw [← integral_add (hm.integrable_kinetic.add (hm.integrable_coulomb g.molecule))
    (hm.integrable_sq.const_mul A)]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i))
    ((hm.integrable_kinetic.add (hm.integrable_coulomb g.molecule)).add (hm.integrable_sq.const_mul A)) ?_
  filter_upwards [hp] with x hx
  simp only [sectorSlotDensity,Pi.add_apply,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,Fintype.sum_prod_type]
  by_cases h : f x = 0
  · simp [h]
  rw [Finset.sum_add_distrib] at hx
  linarith [mul_le_mul_of_nonneg_right (hx h) (sq_nonneg ‖f x‖)]

def OnCell (a : Fin 3 → Fin 3) (R : ℝ) (f : Config 3 → ℂ) : Prop :=
  ∀ x, f x ≠ 0 → ∀ i, dist (pos x i) (g.position (a i)) < R

def repulsion (x : Config 3) :=
  ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0

lemma cell_compare (hf : IsTest f) (a : Fin 3 → Fin 3) (hR : 0 < R) (hD : 2*R ≤ D)
    (hs : OnCell g a R f) (s P : ℝ) (hp : ∀ᵐ x : Config 3, f x ≠ 0 → P ≤ repulsion x) :
    (∑ i, ∫ x, sectorSlotDensity (atomicPotential (g.position (a i))) s f i x) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) + (3*s + 12/D - P) * ∫ x, ‖f x‖ ^ 2 := by
  refine slot_sum_le g hf (fun i => atomicPotential (g.position (a i))) (fun _ => s)
    (fun _ => atomic_locallyIntegrable _) _ ?_
  filter_upwards [hp] with x hx h
  have hh (i : Fin 3) : atomicPotential (g.position (a i)) (pos x i) ≤
      -g.molecule.potential (pos x i) + 4/D := by
    have hn : pos x i ∉ exterior g R := fun hh => (hs x h i).not_ge (hh (a i))
    simpa only [penalizedPotential, Set.indicator_of_notMem hn, sub_zero] using
      near_nucleus g hR hD (a i) (hs x h i)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht ⊢
  unfold Molecule.coulombEnergy
  unfold repulsion at hx
  rw [show (12:ℝ)/D = 3*(4/D) by ring]
  linarith [hx h]

namespace AtomicTrial

variable (T : AtomicTrial R K)

/-- A normalized near-ground product gives a one-dimensional low subspace
on each occupied cell. The site assignment can be any permutation. -/
theorem cell_gap (hf : IsTest f) (a : Fin 3 → Fin 3) (hR : 0 < R) (hD : 2*R ≤ D)
    (hs : OnCell g a R f) (hK : 0 ≤ K) (hsmall : 8 * (K/R^2) ≤ atomicGap) :
    atomicGap / 4 * ((∫ x, ‖f x‖^2) - ‖∫ x, ⟪T.product g a x,f x⟫_ℂ‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) +
        (3/2 + 6*(K/R^2) + 12/D) * ∫ x, ‖f x‖ ^ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (product_projection_le
    (b := fun i => T.site (g.position (a i))) (fun _ => T.site_mem _) (fun _ => T.site_norm _) hf.memLp)
    (div_nonneg atomicGap_pos.le (by norm_num))) ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => T.site_loss hf (g.position (a i)) i hK hsmall)).trans ?_
  refine (cell_compare g hf a hR hD hs _ 0 (ae_of_all _ (fun x _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity))).trans_eq ?_
  ring

end AtomicTrial

private theorem sum_nonneg_of_shift {v : R3 → ℝ} {s : ℝ} (hf : IsTest f)
    (hv : LocallyIntegrable v volume) (hs : ValidFormShift ℂ v s) (i : Fin 3) :
    0 ≤ ∫ x, sectorSlotDensity v s f i x := by
  have hp : Integrable (fun x => (v (pos x i) + s) * ‖f x‖ ^ 2) :=
    integrable_sectorSlotPotential (hv.add (locallyIntegrable_const s)) hf i
  rw [integral_sectorSlotDensity_eq_shiftedForms hf i hp]
  exact integral_nonneg fun z => hs _ (isTest_sectorSlotSlice hf i z)

theorem repeated_cell_gap (hf : IsTest f) (a : Fin 3 → Fin 3) (hR : 0 < R) (hD : 2*R ≤ D)
    (hs : OnCell g a R f) (ha : ¬Function.Injective a) :
    (-3/2 - 12/D + 1/(2*R)) * (∫ x, ‖f x‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) := by
  have hp : ∀ᵐ x : Config 3, f x ≠ 0 → 1/(2*R) ≤ repulsion x := by
    have hh : ∃ i j, i < j ∧ a i = a j := by
      unfold Function.Injective at ha
      push Not at ha
      obtain ⟨i,j,h,h'⟩ := ha
      rcases h'.lt_or_gt with h1|h1
      · exact ⟨i,j,h1,h⟩
      · exact ⟨j,i,h1,h.symm⟩
    obtain ⟨i,j,hij,he⟩ := hh
    filter_upwards [(isRelative_sub hij.ne).ae_ne 0] with x hx h
    rw [sub_zero] at hx
    have hrep (j k : Fin 3) :
        0 ≤ if j < k then 1 / dist (pos x j) (pos x k) else 0 := by split <;> positivity
    have hr (j : Fin 3) := Finset.sum_nonneg (s := Finset.univ) fun k _ => hrep j k
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => hrep i k) (Finset.mem_univ j))
    rw [ite_eq_left hij]
    refine one_div_le_one_div_of_le (dist_pos.mpr (sub_ne_zero.mp hx)) ?_
    have hi := hs x h i
    rw [he] at hi
    linarith [hs x h j,dist_triangle_right (pos x i) (pos x j) (g.position (a j))]
  have h₀ (z : R3) : ValidFormShift ℂ (atomicPotential z) (1/2) := by
    apply complex_shift (atomic_locallyIntegrable z)
    intro u hu
    rw [← density_integral (atomic_locallyIntegrable z) hu]
    exact atomic_lower z _ hu
  have hb := (Finset.sum_nonneg fun i _ => sum_nonneg_of_shift hf (atomic_locallyIntegrable _)
    (h₀ (g.position (a i))) i).trans (cell_compare g hf a hR hD hs (1/2) _ hp)
  linarith

theorem exterior_cell_gap (hf : IsTest f) {s η : ℝ} (hη : 0 ≤ η)
    (hs : ValidFormShift ℂ (penalizedPotential g R η) s)
    (ho : ∀ x, f x ≠ 0 → ∃ j, pos x j ∈ exterior g R) :
    (-3*s + η) * (∫ x, ‖f x‖^2) ≤ energyForm g.molecule f (fun i => partialDeriv i f) := by
  have hv := penalized_locallyIntegrable g R η
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ => sum_nonneg_of_shift hf hv hs i
  have hp : ∀ᵐ x : Config 3, f x ≠ 0 →
      (∑ i, (penalizedPotential g R η (pos x i) + s)) ≤
        g.molecule.coulombEnergy x + (3*s - η) := by
    refine ae_of_all _ fun x hx => ?_
    obtain ⟨i,hi⟩ := ho x hx
    have h1 (j : Fin 3) : 0 ≤ (exterior g R).indicator (fun _ => η) (pos x j) :=
      Set.indicator_nonneg (fun _ _ => hη) _
    have h2 := Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)
    rw [Set.indicator_of_mem hi] at h2
    have h3 : 0 ≤ repulsion x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity
    simp only [Molecule.coulombEnergy,penalizedPotential,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    unfold repulsion at h3
    linarith
  have h' := h.trans (slot_sum_le g hf (fun _ => penalizedPotential g R η) (fun _ => s)
    (fun _ => hv) _ hp)
  linarith

namespace AtomicTrial

variable (T : AtomicTrial R K)

lemma product_norm (a : Fin 3 → Fin 3) :
    (∫ x, ‖T.product g a x‖ ^ 2) = 1 := by
  simp only [product,cellProbe,norm_prod,← Finset.prod_pow]
  rw [integral_pos_prod (fun i y => ‖T.site (g.position (a i)) y‖ ^ 2)]
  simp [T.site_norm]

lemma product_orthogonal (hD : 2*R ≤ D) {a b : Fin 3 → Fin 3} (h : a ≠ b) :
    (∫ x, ⟪T.product g a x,T.product g b x⟫_ℂ) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  by_cases h₁ : T.product g a x = 0
  · simp [h₁]
  by_cases h₂ : T.product g b x = 0
  · simp [h₂]
  have hd := dist_triangle_left (g.position (a i)) (g.position (b i)) (pos x i)
  rw [g.equilateral _ _ hi] at hd
  linarith [T.product_support g a h₁ i,T.product_support g b h₂ i]

theorem separated_cell_gap (hf : IsTest f) (π : Equiv.Perm (Fin 3))
    (hR : 0 < R) (hD : 2*R ≤ D) (hs : OnCell g π R f)
    (hK : 0 ≤ K) (hsmall : 8 * (K/R^2) ≤ atomicGap)
    (ho : (∫ x, ⟪T.product g π x,f x⟫_ℂ) = 0) :
    (-3/2 + atomicGap/4 - 6*(K/R^2) - 12/D) * (∫ x, ‖f x‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) := by
  have h := T.cell_gap g hf π hR hD hs hK hsmall
  rw [ho,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  linarith

end AtomicTrial

end MolecularGround.Fractional.Trimer
