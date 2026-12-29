module

public import MolecularGround.Fractional.TrimerLocalizedGap

/-! Two-spectator local product-space coercivity from the binary IMS cuts. -/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Hydrogen

variable {D R K B C : ℝ} {f : Config 2 → ℂ} {θ : Config 2 → ℝ}

namespace AtomicTrial

variable (T : AtomicTrial R K)

private lemma ionic_slot_integrable (hf : IsTest f) (z : R3) (j : Fin 2) (s : ℝ) :
    Integrable (sectorSlotDensity (atomicPotential z) s f j) :=
  ((integrable_finsetSum _ fun a _ =>
    (hf.partialDeriv (j, a)).memLp.integrable_norm_pow two_ne_zero).const_mul _).add
      (integrable_sectorSlotPotential ((atomic_locallyIntegrable z).add (locallyIntegrable_const s)) hf j)

lemma ionic_site_loss (hf : IsTest f) (z : R3) (j : Fin 2) (hK : 0 ≤ K)
    (hsmall : 8 * (K/R^2) ≤ atomicGap) :
    atomicGap / 4 * loss (T.site z) j f ≤
      ∫ x, sectorSlotDensity (atomicPotential z) (1/2 + 2*(K/R^2)) f j x := by
  let s := 1/2 + 2*(K/R^2)
  have hpot : Integrable (fun x => (atomicPotential z (pos x j) + s) * ‖f x‖^2) :=
    integrable_sectorSlotPotential ((atomic_locallyIntegrable z).add (locallyIntegrable_const s)) hf j
  have hint := ionic_slot_integrable hf z j s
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

def ionProduct (g : EquilateralTrimer D) (a : Fin 2 → Fin 3) :=
  cellProbe (fun i => T.site (g.position (a i)))

lemma ionProduct_mem (g : EquilateralTrimer D) (a : Fin 2 → Fin 3) :
    MemLp (T.ionProduct g a) 2 volume := cellProbe_mem (fun _ => T.site_mem _)

lemma ionProduct_support (g : EquilateralTrimer D) (a : Fin 2 → Fin 3) {x : Config 2}
    (hx : T.ionProduct g a x ≠ 0) (i : Fin 2) : dist (pos x i) (g.position (a i)) < R := by
  by_contra! h
  rw [dist_eq_norm] at h
  apply hx
  unfold ionProduct cellProbe
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [site,translate,T.vanish _ h]

end AtomicTrial

variable (g : EquilateralTrimer D)

lemma ionic_slot_sum_le (hf : IsTest f) (v : Fin 2 → R3 → ℝ) (s : Fin 2 → ℝ)
    (hv : ∀ i, LocallyIntegrable (v i) volume) (A : ℝ)
    (hp : ∀ᵐ x : Config 2, f x ≠ 0 → (∑ i, (v i (pos x i) + s i)) ≤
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

def OnIonCell (a : Fin 2 → Fin 3) (R : ℝ) (f : Config 2 → ℂ) : Prop :=
  ∀ x, f x ≠ 0 → ∀ i, dist (pos x i) (g.position (a i)) < R

def ionicRepulsion (x : Config 2) :=
  ∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0

lemma ion_cell_compare (hf : IsTest f) (a : Fin 2 → Fin 3) (hR : 0 < R) (hD : 2*R ≤ D)
    (hs : OnIonCell g a R f) (s P : ℝ) (hp : ∀ᵐ x : Config 2, f x ≠ 0 → P ≤ ionicRepulsion x) :
    (∑ i, ∫ x, sectorSlotDensity (atomicPotential (g.position (a i))) s f i x) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) + (2*s + 8/D - P) * ∫ x, ‖f x‖ ^ 2 := by
  refine ionic_slot_sum_le g hf (fun i => atomicPotential (g.position (a i))) (fun _ => s)
    (fun _ => atomic_locallyIntegrable _) _ ?_
  filter_upwards [hp] with x hx h
  have hh (i : Fin 2) : atomicPotential (g.position (a i)) (pos x i) ≤
      -g.molecule.potential (pos x i) + 4/D := by
    have hn : pos x i ∉ exterior g R := fun hh => (hs x h i).not_ge (hh (a i))
    simpa only [penalizedPotential, Set.indicator_of_notMem hn, sub_zero] using
      near_nucleus g hR hD (a i) (hs x h i)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht ⊢
  unfold Molecule.coulombEnergy
  unfold ionicRepulsion at hx
  rw [show (8:ℝ)/D = 2*(4/D) by ring]
  linarith [hx h]


private theorem ionic_sum_nonneg_of_shift {v : R3 → ℝ} {s : ℝ} (hf : IsTest f)
    (hv : LocallyIntegrable v volume) (hs : ValidFormShift ℂ v s) (i : Fin 2) :
    0 ≤ ∫ x, sectorSlotDensity v s f i x := by
  have hp : Integrable (fun x => (v (pos x i) + s) * ‖f x‖ ^ 2) :=
    integrable_sectorSlotPotential (hv.add (locallyIntegrable_const s)) hf i
  rw [integral_sectorSlotDensity_eq_shiftedForms hf i hp]
  exact integral_nonneg fun z => hs _ (isTest_sectorSlotSlice hf i z)

/-- Repeated ionic cells retain a uniform repulsion penalty. -/
theorem ion_repeated_cell_gap (hf : IsTest f) (a : Fin 2 → Fin 3)
    (hR : 0 < R) (hD : 2*R ≤ D) (hs : OnIonCell g a R f) (ha : ¬Function.Injective a) :
    (-1-8/D+1/(2*R)) * (∫ x, ‖f x‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) := by
  have he : a 0 = a 1 := by
    by_contra h
    apply ha
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hp : ∀ᵐ x : Config 2, f x ≠ 0 → 1/(2*R) ≤ ionicRepulsion x := by
    filter_upwards [(isRelative_sub (by decide : (0 : Fin 2) ≠ 1)).ae_ne 0] with x hx h
    rw [sub_zero] at hx
    have hi := hs x h 0
    rw [he] at hi
    have hdist := dist_triangle_right (pos x 0) (pos x 1) (g.position (a 1))
    have hpos : 0 < dist (pos x 0) (pos x 1) := dist_pos.mpr (sub_ne_zero.mp hx)
    have hb : dist (pos x 0) (pos x 1) ≤ 2*R := by linarith [hs x h 1]
    simpa [ionicRepulsion, Fin.sum_univ_two] using one_div_le_one_div_of_le hpos hb
  have h₀ (z : R3) : ValidFormShift ℂ (atomicPotential z) (1/2) := by
    apply complex_shift (atomic_locallyIntegrable z)
    intro u hu
    rw [← density_integral (atomic_locallyIntegrable z) hu]
    exact atomic_lower z _ hu
  have hb := (Finset.sum_nonneg fun i _ => ionic_sum_nonneg_of_shift hf
    (atomic_locallyIntegrable _) (h₀ (g.position (a i))) i).trans
      (ion_cell_compare g hf a hR hD hs (1/2) _ hp)
  linarith

theorem ionic_exterior_cell_gap (hf : IsTest f) {s η : ℝ} (hη : 0 ≤ η)
    (hs : ValidFormShift ℂ (penalizedPotential g R η) s)
    (ho : ∀ x, f x ≠ 0 → ∃ j, pos x j ∈ exterior g R) :
    (-2*s + η) * (∫ x, ‖f x‖^2) ≤ energyForm g.molecule f (fun i => partialDeriv i f) := by
  have hv := penalized_locallyIntegrable g R η
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ => ionic_sum_nonneg_of_shift hf hv hs i
  have hp : ∀ᵐ x : Config 2, f x ≠ 0 →
      (∑ i, (penalizedPotential g R η (pos x i) + s)) ≤
        g.molecule.coulombEnergy x + (2*s - η) := by
    refine ae_of_all _ fun x hx => ?_
    obtain ⟨i,hi⟩ := ho x hx
    have h1 (j : Fin 2) : 0 ≤ (exterior g R).indicator (fun _ => η) (pos x j) :=
      Set.indicator_nonneg (fun _ _ => hη) _
    have h2 := Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)
    rw [Set.indicator_of_mem hi] at h2
    have h3 : 0 ≤ ionicRepulsion x :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity
    simp only [Molecule.coulombEnergy,penalizedPotential,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    unfold ionicRepulsion at h3
    linarith
  have h' := h.trans (ionic_slot_sum_le g hf (fun _ => penalizedPotential g R η) (fun _ => s)
    (fun _ => hv) _ hp)
  linarith

namespace AtomicTrial

variable (T : AtomicTrial R K)

lemma ionProduct_norm (a : Fin 2 → Fin 3) :
    (∫ x, ‖T.ionProduct g a x‖ ^ 2) = 1 := by
  simp only [ionProduct,cellProbe,norm_prod,← Finset.prod_pow]
  rw [integral_pos_prod (fun i y => ‖T.site (g.position (a i)) y‖ ^ 2)]
  simp [T.site_norm]

lemma ionProduct_orthogonal (hD : 2*R ≤ D) {a b : Fin 2 → Fin 3} (h : a ≠ b) :
    (∫ x, ⟪T.ionProduct g a x,T.ionProduct g b x⟫_ℂ) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  by_cases h₁ : T.ionProduct g a x = 0
  · simp [h₁]
  by_cases h₂ : T.ionProduct g b x = 0
  · simp [h₂]
  have hd := dist_triangle_left (g.position (a i)) (g.position (b i)) (pos x i)
  rw [g.equilateral _ _ hi] at hd
  linarith [T.ionProduct_support g a h₁ i,T.ionProduct_support g b h₂ i]


end AtomicTrial


private lemma ion_split_grad (hf : IsTest f) (hθ : ContDiff ℝ ∞ θ) (i : Fin 2 × Fin 3) (x : Config 2) :
    ‖partialDeriv i (fun y => Real.cos (θ y) • f y) x‖ ^ 2 +
    ‖partialDeriv i (fun y => Real.sin (θ y) • f y) x‖ ^ 2 =
    ‖partialDeriv i f x‖^2 + partialDeriv i θ x ^ 2 * ‖f x‖ ^ 2 := by
  have hc : partialDeriv i (fun y => Real.cos (θ y)) x =
      -Real.sin (θ x) * partialDeriv i θ x := by
    simp [partialDeriv, fderiv_cos (hθ.differentiable (by simp) x)]
  have hs : partialDeriv i (fun y => Real.sin (θ y)) x =
      Real.cos (θ x) * partialDeriv i θ x := by
    simp [partialDeriv, fderiv_sin (hθ.differentiable (by simp) x)]
  erw [partialDeriv_smul ((Real.contDiff_cos.comp hθ).differentiable (by simp) x)
      (hf.smooth.differentiable (by simp) x),
    partialDeriv_smul ((Real.contDiff_sin.comp hθ).differentiable (by simp) x)
      (hf.smooth.differentiable (by simp) x),hc,hs]
  simp only [Function.comp_apply,norm_add_sq_real, real_inner_smul_left,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linear_combination (‖partialDeriv i f x‖ ^ 2 + partialDeriv i θ x ^ 2 * ‖f x‖ ^ 2) *
    Real.sin_sq_add_cos_sq (θ x)

variable (g : EquilateralTrimer D)

private def ion_excess (s : ℝ) (f : Config 2 → ℂ) (x : Config 2) :=
  1/2 * ∑ i, ‖partialDeriv i f x‖^2 + g.molecule.coulombEnergy x * ‖f x‖^2 - s * ‖f x‖^2

private lemma ion_excess_int (hf : IsTest f) (s : ℝ) : Integrable (ion_excess g s f) :=
  (hf.hasH1Gradient.integrable_kinetic.add (hf.hasH1Gradient.integrable_coulomb _)).sub
    (hf.hasH1Gradient.integrable_sq.const_mul s)

private lemma ion_excess_eq (hf : IsTest f) (s : ℝ) :
    (∫ x, ion_excess g s f x) =
      energyForm g.molecule f (fun i => partialDeriv i f) - s * ∫ x, ‖f x‖^2 := by
  unfold ion_excess energyForm
  erw [integral_sub (hf.hasH1Gradient.integrable_kinetic.add (hf.hasH1Gradient.integrable_coulomb _))
    (hf.hasH1Gradient.integrable_sq.const_mul s),integral_const_mul]
  rfl

private lemma ion_split_ims (hf : IsTest f) (hθ : ContDiff ℝ ∞ θ)
    (hb : ∀ x, ∑ i, (partialDeriv i θ x)^2 ≤ B) (s : ℝ) :
    (∫ x, ion_excess g s (fun y => Real.cos (θ y) • f y) x) +
    (∫ x, ion_excess g s (fun y => Real.sin (θ y) • f y) x) ≤
      ∫ x, ion_excess g (s-B/2) f x := by
  have hc := ion_excess_int g (hf.smul (Real.contDiff_cos.comp hθ)) s
  have hs := ion_excess_int g (hf.smul (Real.contDiff_sin.comp hθ)) s
  erw [← integral_add hc hs]
  refine integral_mono (hc.add hs) (ion_excess_int g hf _) fun x => ?_
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => ion_split_grad hf hθ i x
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul] at h
  simp only [Function.comp_apply,ion_excess,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linear_combination h/2 + (mul_le_mul_of_nonneg_right (hb x) (sq_nonneg ‖f x‖))/2 +
    (g.molecule.coulombEnergy x - s) * ‖f x‖ ^ 2 * Real.sin_sq_add_cos_sq (θ x)

private lemma ion_lift_grad {η : R3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hb : ∀ x, ∑ i, (partialDeriv i η x)^2 ≤ B) (j : Fin 2) (x : Config 2) :
    (∑ i, partialDeriv i (fun y : Config 2 => η (pos y j)) x ^ 2) ≤ B := by
  simp only [partialDeriv_comp_pos hη,Fintype.sum_prod_type,ite_pow,
    zero_pow (by decide : 2 ≠ 0),← Finset.ite_sum_zero]
  simpa using hb (pos x j)

namespace AtomicTrial
variable (T : AtomicTrial R K)

def ionProjectionMassOn (J : Finset (Fin 2 → Fin 3)) (f : Config 2 → ℂ) :=
  ∑ π ∈ J, ‖∫ x, ⟪T.ionProduct g π x,f x⟫_ℂ‖^2

def ionProjectionMass (f : Config 2 → ℂ) := T.ionProjectionMassOn g Finset.univ f

private lemma ion_split_mass (J : Finset (Fin 2 → Fin 3)) {η : R3 → ℝ} (i : Fin 2) (j : Fin 3) (hD : 3*R ≤ D)
    (h₀ : ∀ y, dist y (g.position j) ≤ R → η y = 0)
    (h₁ : ∀ y, 2*R ≤ dist y (g.position j) → η y = Real.pi/2) :
    T.ionProjectionMassOn g J (fun x => Real.cos (η (pos x i)) • f x) +
    T.ionProjectionMassOn g J (fun x => Real.sin (η (pos x i)) • f x) = T.ionProjectionMassOn g J f := by
  unfold ionProjectionMassOn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  let p := T.ionProduct g π
  let t : ℝ := if π i = j then 0 else Real.pi/2
  have he (x : Config 2) (hx : p x ≠ 0) : η (pos x i) = t := by
    have hh := T.ionProduct_support g π hx i
    unfold t
    split
    · rename_i hi
      rw [hi] at hh
      exact h₀ _ hh.le
    · rename_i hi
      have hd := dist_triangle_left (g.position (π i)) (g.position j) (pos x i)
      rw [g.equilateral _ _ hi] at hd
      exact h₁ _ (by linarith)
  have hi (F : ℝ → ℝ) :
      (∫ x, ⟪T.ionProduct g π x,F (η (pos x i)) • f x⟫_ℂ) =
        F t • (∫ x, ⟪T.ionProduct g π x,f x⟫_ℂ) := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : T.ionProduct g π x = 0
    · simp [h]
    dsimp only
    rw [he x h]
    simp [RCLike.inner_apply,Complex.real_smul,mul_assoc]
  rw [hi Real.cos,hi Real.sin]
  simp only [t]
  split <;> simp

private def ion_resolved (R : ℝ) (f : Config 2 → ℂ) (p : Fin 2 × Fin 3) :=
  (∀ x, f x ≠ 0 → dist (pos x p.1) (g.position p.2) < 2*R) ∨
  (∀ x, f x ≠ 0 → R ≤ dist (pos x p.1) (g.position p.2))

private lemma ion_resolved_mono {p : Fin 2 × Fin 3} (h : ion_resolved g R f p)
    (a : Config 2 → ℝ) : ion_resolved g R (fun x => a x • f x) p := by
  rcases h with h|h
  · exact Or.inl fun x hx => h x (fun he => hx (by simp [he]))
  · exact Or.inr fun x hx => h x (fun he => hx (by simp [he]))

private lemma ion_inner_cell_gap (hf : IsTest f) (a : Fin 2 → Fin 3) (hR : 0 < R) (hD : 2*(2*R) ≤ D)
    (hs : OnIonCell g a (2*R) f) (hK : 0 ≤ K) (hsmall : 8 * (K/R^2) ≤ atomicGap) :
    atomicGap / 4 * ((∫ x, ‖f x‖^2) - ‖∫ x, ⟪T.ionProduct g a x,f x⟫_ℂ‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) +
        (1 + 4*(K/R^2) + 8/D) * ∫ x, ‖f x‖ ^ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (product_projection_le
    (b := fun i => T.site (g.position (a i))) (fun _ => T.site_mem _) (fun _ => T.site_norm _) hf.memLp)
    (div_nonneg atomicGap_pos.le (by norm_num))) ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => T.ionic_site_loss hf (g.position (a i)) i hK hsmall)).trans ?_
  refine (ion_cell_compare g hf a (by positivity) hD hs _ 0 (ae_of_all _ (fun x _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity))).trans_eq ?_
  ring

set_option maxHeartbeats 600000 in
private lemma ion_terminal (J : Finset (Fin 2 → Fin 3)) (hf : IsTest f) (hR : 0 < R) (hD : 4*R ≤ D) (hK : 0 ≤ K)
    (hsmall : 8 * (K/R^2) ≤ atomicGap)
    (hshift : ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) (1/2 + 1/(16*R)))
    {A : ℝ} (hs : A ≤ -1 + atomicGap/4 - 4*(K/R^2) - 8/D)
    (he : A ≤ -2*(1/2 + 1/(16*R)) + 1/(2*R))
    (hDrop : ∀ a ∉ J, ¬Function.Injective a ∧ A ≤ -1-8/D+1/(4*R))
    (h : ∀ p, ion_resolved g R f p) :
    0 ≤ (∫ x, ion_excess g A f x) + atomicGap/4 * T.ionProjectionMassOn g J f := by
  rw [ion_excess_eq g hf]
  have hm : 0 ≤ ∫ x, ‖f x‖^2 := integral_nonneg fun _ => sq_nonneg _
  have hp := div_nonneg atomicGap_pos.le (by norm_num : (0:ℝ) ≤ 4)
  have h₀ : 0 ≤ atomicGap/4 * T.ionProjectionMassOn g J f :=
    mul_nonneg hp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hnear : ∀ i, ∃ j, ∀ x, f x ≠ 0 → dist (pos x i) (g.position j) < 2*R
  · choose a ha using hnear
    have hcell : OnIonCell g a (2*R) f := fun x hx i => ha i x hx
    have hd : 2*(2*R) ≤ D := by linarith
    by_cases haJ : a ∈ J
    · have hmass : ‖∫ x, ⟪T.ionProduct g a x,f x⟫_ℂ‖^2 ≤ T.ionProjectionMassOn g J f := by
        unfold ionProjectionMassOn
        exact Finset.single_le_sum (f := fun σ : Fin 2 → Fin 3 =>
          ‖∫ x, ⟪T.ionProduct g σ x,f x⟫_ℂ‖^2) (fun _ _ => sq_nonneg _) haJ
      linarith [T.ion_inner_cell_gap g hf a hR hd hcell hK hsmall,
        mul_le_mul_of_nonneg_right hs hm, mul_le_mul_of_nonneg_left hmass hp]
    · obtain ⟨hrep,hA⟩ := hDrop a haJ
      have hh := ion_repeated_cell_gap g hf a (by positivity) hd hcell hrep
      rw [show (2:ℝ)*(2*R) = 4*R by ring] at hh
      linarith only [hh, mul_le_mul_of_nonneg_right hA hm, h₀]
  · push Not at hnear
    obtain ⟨i,hi⟩ := hnear
    have ho : ∀ x, f x ≠ 0 → ∃ j, pos x j ∈ exterior g R := by
      intro x hx
      refine ⟨i,fun j => ?_⟩
      rcases h (i,j) with h1|h1
      · obtain ⟨y,hy,hy'⟩ := hi j
        exact (hy'.not_gt (h1 y hy)).elim
      exact h1 x hx
    linarith [ionic_exterior_cell_gap g hf (by positivity) hshift ho, mul_le_mul_of_nonneg_right he hm]

private lemma ion_branch (J : Finset (Fin 2 → Fin 3)) {A : ℝ} (hD : 3*R ≤ D)
    (hcut : ∀ j, ∃ η : R3 → ℝ, ContDiff ℝ ∞ η ∧
      (∀ x, dist x (g.position j) ≤ R → η x = 0) ∧
      (∀ x, 2*R ≤ dist x (g.position j) → η x = Real.pi/2) ∧
      ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ B)
    (hend : ∀ u, IsTest u → (∀ p, ion_resolved g R u p) →
      0 ≤ (∫ x, ion_excess g A u x) + atomicGap/4 * T.ionProjectionMassOn g J u)
    (S : Finset (Fin 2 × Fin 3)) (hf : IsTest f)
    (h : ∀ p ∉ S, ion_resolved g R f p) :
    0 ≤ (∫ x, ion_excess g (A - S.card*(B/2)) f x) + atomicGap/4 * T.ionProjectionMassOn g J f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using hend f hf (fun p => h p (by simp))
  | @insert p S hp ih =>
    obtain ⟨η,hη,h₀,h₁,hb⟩ := hcut p.2
    let a := fun x : Config 2 => η (pos x p.1)
    have ha : ContDiff ℝ ∞ a := contDiff_comp_pos hη p.1
    let c (x : Config 2) := Real.cos (a x) • f x
    let w (x : Config 2) := Real.sin (a x) • f x
    have hc : IsTest c := hf.smul (Real.contDiff_cos.comp ha)
    have hw : IsTest w := hf.smul (Real.contDiff_sin.comp ha)
    have hc' := ih hc (by
      intro q hq
      by_cases he : q = p
      · subst q
        left
        intro x hx
        by_contra! hn
        exact hx (by simp [c,a,h₁ _ hn])
      exact ion_resolved_mono g (h q (by simp [he,hq])) (fun x => Real.cos (a x)))
    have hw' := ih hw (by
      intro q hq
      by_cases he : q = p
      · subst q
        right
        intro x hx
        by_contra! hn
        exact hx (by simp [w,a,h₀ _ hn.le])
      exact ion_resolved_mono g (h q (by simp [he,hq])) (fun x => Real.sin (a x)))
    let s := A - S.card*(B/2)
    have he : T.ionProjectionMassOn g J c + T.ionProjectionMassOn g J w = T.ionProjectionMassOn g J f :=
      T.ion_split_mass g J p.1 p.2 hD h₀ h₁
    have hi : (∫ x, ion_excess g s c x) + (∫ x, ion_excess g s w x) ≤
        ∫ x, ion_excess g (s-B/2) f x := ion_split_ims g hf ha (ion_lift_grad hη hb p.1) s
    rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one,
      show A - (S.card + 1 : ℝ)*(B/2) = s-B/2 by unfold s; ring,← he]
    unfold s at *
    linarith only [hc',hw',hi]

private theorem ion_smooth_lower_on (J : Finset (Fin 2 → Fin 3)) (hf : IsTest f) (hR : 0 < R) (hD : 4*R ≤ D) (hK : 0 ≤ K)
    (hsmall : 8 * (K/R^2) ≤ atomicGap)
    (hshift : ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) (1/2 + 1/(16*R)))
    {A : ℝ} (hs : A ≤ -1 + atomicGap/4 - 4*(K/R^2) - 8/D)
    (he : A ≤ -2*(1/2 + 1/(16*R)) + 1/(2*R))
    (hDrop : ∀ a ∉ J, ¬Function.Injective a ∧ A ≤ -1-8/D+1/(4*R))
    (hcut : ∀ j, ∃ η : R3 → ℝ, ContDiff ℝ ∞ η ∧
      (∀ x, dist x (g.position j) ≤ R → η x = 0) ∧
      (∀ x, 2*R ≤ dist x (g.position j) → η x = Real.pi/2) ∧
      ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ B) :
    (A - 6*(B/2)) * (∫ x, ‖f x‖^2) ≤ energyForm g.molecule f (fun i => partialDeriv i f) +
      atomicGap/4 * T.ionProjectionMassOn g J f := by
  have h := T.ion_branch g J (by linarith) hcut
    (fun _ hu => T.ion_terminal g J hu hR hD hK hsmall hshift hs he hDrop) Finset.univ hf (by simp)
  rw [ion_excess_eq g hf,Finset.card_univ,Fintype.card_prod,Fintype.card_fin 2,Fintype.card_fin 3] at h
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at h
  linarith


theorem ion_smooth_lower (hf : IsTest f) (hR : 0 < R) (hD : 4*R ≤ D) (hK : 0 ≤ K)
    (hsmall : 8 * (K/R^2) ≤ atomicGap)
    (hshift : ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) (1/2 + 1/(16*R)))
    {A : ℝ} (hs : A ≤ -1 + atomicGap/4 - 4*(K/R^2) - 8/D)
    (he : A ≤ -2*(1/2 + 1/(16*R)) + 1/(2*R))
    (hcut : ∀ j, ∃ η : R3 → ℝ, ContDiff ℝ ∞ η ∧
      (∀ x, dist x (g.position j) ≤ R → η x = 0) ∧
      (∀ x, 2*R ≤ dist x (g.position j) → η x = Real.pi/2) ∧
      ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ B) :
    (A - 6*(B/2)) * (∫ x, ‖f x‖^2) ≤ energyForm g.molecule f (fun i => partialDeriv i f) +
      atomicGap/4 * T.ionProjectionMass g f :=
  T.ion_smooth_lower_on g Finset.univ hf hR hD hK hsmall hshift hs he
    (fun a ha => (ha (Finset.mem_univ a)).elim) hcut

end AtomicTrial

namespace AtomicTrial

variable (T : AtomicTrial R K) (g : EquilateralTrimer D)

private lemma tendsto_ionProjectionMass (J : Finset (Fin 2 → Fin 3)) {f : Config 2 → ℂ} {u : ℕ → Config 2 → ℂ}
    (h : L2Limit Set.univ u f) :
    Tendsto (fun k => T.ionProjectionMassOn g J (u k)) atTop (𝓝 (T.ionProjectionMassOn g J f)) := by
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u h.memLp f h.memLp_limit).2 h.tendsto
  refine tendsto_finsetSum _ fun a _ => ?_
  have hp := T.ionProduct_mem g a
  have hi := (tendsto_const_nhds (x := hp.toLp _)).inner (𝕜 := ℂ) ht
  simpa only [fun k => inner_eq_integral_of_ae (𝕜 := ℂ) hp.coeFn_toLp (h.memLp k).coeFn_toLp,
    inner_eq_integral_of_ae (𝕜 := ℂ) hp.coeFn_toLp h.memLp_limit.coeFn_toLp] using hi.norm.pow 2

private theorem ion_h1_lower (J : Finset (Fin 2 → Fin 3)) {L : ℝ} (hs : ∀ f, IsTest f → L * (∫ x, ‖f x‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) + atomicGap/4 * T.ionProjectionMassOn g J f)
    {w : Config 2 → ℂ} {dw : Fin 2 × Fin 3 → Config 2 → ℂ} (hw : HasH1Gradient w dw) :
    L * (∫ x, ‖w x‖^2) ≤ energyForm g.molecule w dw + atomicGap/4 * T.ionProjectionMassOn g J w := by
  obtain ⟨u, hu, hL, hG⟩ := exists_smoothCompact_H1_l2Limit hw
  have hq := tendsto_coulombEnergyForm (mol := g.molecule)
    (fun k => (hu k).hasH1Gradient) hw hL hG
  exact le_of_tendsto_of_tendsto' (hL.tendsto_integral_sq.const_mul L)
    (hq.add ((T.tendsto_ionProjectionMass g J hL).const_mul _)) (fun k => hs _ (hu k))

private theorem ion_uniform_smooth_on (J : Finset (Fin 2 → Fin 3))
    (hJ : ∀ a ∉ J, ¬Function.Injective a) (hR : 13 ≤ R) (hK : 0 < K) (hC : 0 ≤ C)
    (h1 : 384*K ≤ R) (h2 : 96*C ≤ R) (h3 : 2/atomicGap ≤ R)
    (hcut : ∀ r : ℝ, 0 < r → ∀ z : R3, ∃ η : R3 → ℝ, ContDiff ℝ ∞ η ∧
      (∀ x, dist x z ≤ r/2 → η x = 0) ∧ (∀ x, r ≤ dist x z → η x = Real.pi/2) ∧
      ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ r⁻¹ ^ 2 * C)
    (hD : 384*R ≤ D) {f : Config 2 → ℂ} (hf : IsTest f) :
    (-1 + 1/(16*R)) * (∫ x, ‖f x‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) + atomicGap/4 * T.ionProjectionMassOn g J f := by
  have hr : 0 < R := by linarith
  have hd : 0 < D := by linarith
  have hδ : 2/R ≤ atomicGap := by
    rw [div_le_iff₀ atomicGap_pos] at h3
    rw [div_le_iff₀ hr,mul_comm]
    exact h3
  have hK' : K/R^2 ≤ 1/(384*R) := by field_simp; linarith
  have hC' : R⁻¹ ^ 2 * C ≤ 1/(96*R) := by field_simp; linarith
  have hC'' : (2*R)⁻¹ ^ 2 * C ≤ 1/(96*R) := by field_simp; linarith
  have hD' : 1/D ≤ 1/(384*R) := one_div_le_one_div_of_le (by positivity) hD
  have hp : 0 < 1/R := by positivity
  have hcost : 4/D + 3*(R⁻¹ ^ 2 * C/2) ≤ 1/(16*R) := by
    simp only [div_eq_mul_inv,mul_inv_rev] at hC' hD' hp ⊢
    linarith
  have hshift := complex_shift (penalized_locallyIntegrable g R _) (real_penalized_shift
    atomic_lower hR (by linarith) (by positivity : 0 ≤ R⁻¹ ^ 2 * C)
    (fun i => hcut R hr (g.position i)) hcost)
  have hθ (j) := hcut (2*R) (by positivity) (g.position j)
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hθ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
    (T.ion_smooth_lower_on g J hf hr (by linarith) hK.le ?_ hshift (A := -1+1/(8*R)) ?_ ?_
      (fun a ha => ⟨hJ a ha, ?_⟩) hθ)
  all_goals
    simp only [div_eq_mul_inv,mul_inv_rev] at hC'' hK' hD' hδ hp ⊢
    linarith

private theorem ion_uniform_smooth (hR : 13 ≤ R) (hK : 0 < K) (hC : 0 ≤ C)
    (h1 : 384*K ≤ R) (h2 : 96*C ≤ R) (h3 : 2/atomicGap ≤ R)
    (hcut : ∀ r : ℝ, 0 < r → ∀ z : R3, ∃ η : R3 → ℝ, ContDiff ℝ ∞ η ∧
      (∀ x, dist x z ≤ r/2 → η x = 0) ∧ (∀ x, r ≤ dist x z → η x = Real.pi/2) ∧
      ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ r⁻¹ ^ 2 * C)
    (hD : 384*R ≤ D) {f : Config 2 → ℂ} (hf : IsTest f) :
    (-1 + 1/(16*R)) * (∫ x, ‖f x‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) + atomicGap/4 * T.ionProjectionMass g f :=
  T.ion_uniform_smooth_on g Finset.univ (fun a h => (h (Finset.mem_univ a)).elim)
    hR hK hC h1 h2 h3 hcut hD hf

/-- Every vector in the finite compact product span has the first-moment
bound directly from support, regardless of the coefficients or spins. -/
theorem ionProductMix_moment (hNuc : ∀ a, ‖g.position a‖ ≤ D)
    (c : (Fin 2 → Fin 3) → ℂ) :
    let w := fun y => ∑ a, c a • T.ionProduct g a y
    MemLp w 2 volume ∧ Integrable (fun y => (∑ j : Fin 2, ‖pos y j‖) * ‖w y‖ ^ 2) ∧
      (∫ y, (∑ j : Fin 2, ‖pos y j‖) * ‖w y‖ ^ 2) ≤ 2 * (D + R) * ∫ y, ‖w y‖ ^ 2 := by
  let w := fun y => ∑ a, c a • T.ionProduct g a y
  have hW : MemLp w 2 volume :=
    memLp_finsetSum Finset.univ fun a _ => (T.ionProduct_mem g a).const_smul (c a)
  let J := fun y : Config 2 => (∑ j : Fin 2, ‖pos y j‖) * ‖w y‖ ^ 2
  have hJ (y : Config 2) : J y ≤ 2 * (D + R) * ‖w y‖ ^ 2 := by
    by_cases hy : w y = 0
    · simp [J, hy]
    have hA : ∃ a, T.ionProduct g a y ≠ 0 := by
      by_contra! h
      apply hy
      simp [w, h]
    obtain ⟨a, ha⟩ := hA
    have hC (j : Fin 2) : ‖pos y j‖ ≤ D + R := by
      have hh := T.ionProduct_support g a ha j
      rw [dist_eq_norm] at hh
      linarith only [hh, hNuc (a j), norm_sub_norm_le (pos y j) (g.position (a j))]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Fin.sum_univ_two]
    linarith only [hC 0, hC 1]
  have hI := (hW.integrable_norm_pow two_ne_zero).const_mul (2 * (D + R))
  have hJm : AEStronglyMeasurable J volume :=
    (continuous_finsetSum _ fun j _ => (continuous_pos j).norm).aestronglyMeasurable.mul
      (hW.aestronglyMeasurable.norm.pow 2)
  have hJI : Integrable J := hI.mono' hJm (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (by dsimp [J]; positivity)]
    exact hJ y)
  refine ⟨hW, hJI, ?_⟩
  exact (integral_mono hJI hI hJ).trans_eq (integral_const_mul _ _)

end AtomicTrial

/-- Fixed compact radius and nine ordered spectator products, chosen before
the triangle separation. -/
structure IonProductGap where
  R : ℝ
  K : ℝ
  radius : 13 ≤ R
  trial : AtomicTrial R K
  smooth : ∀ {D : ℝ} (g : EquilateralTrimer D), 384 * R ≤ D →
    ∀ f, IsTest f → (-1 + 1 / (16 * R)) * (∫ x, ‖f x‖ ^ 2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) +
        atomicGap / 4 * trial.ionProjectionMass g f

/-- The same fixed localized products give a stronger gap when all
distinct occupied-site probes are removed. Repeated cells pay on-site repulsion. -/
theorem exists_ionProductGap_distinct :
    ∃ G : IonProductGap, ∀ {D : ℝ} (g : EquilateralTrimer D), 384*G.R ≤ D →
      ∀ {f : Config 2 → ℂ} {df : Fin 2 × Fin 3 → Config 2 → ℂ},
      HasH1Gradient f df →
        (∀ a : Fin 2 ↪ Fin 3, (∫ x, ⟪G.trial.ionProduct g a x, f x⟫_ℂ) = 0) →
        (-1 + 1/(16*G.R))*(∫ x, ‖f x‖^2) ≤ energyForm g.molecule f df := by
  classical
  obtain ⟨K, hK, hT⟩ := compact_atomic_trials
  obtain ⟨C, hC, hcut⟩ := exists_angles
  obtain ⟨R, hR, h1, h2, h3⟩ := ((eventually_ge_atTop (13 : ℝ)).and
    ((eventually_ge_atTop (384*K)).and ((eventually_ge_atTop (96*C)).and
      (eventually_ge_atTop (2/atomicGap))))).exists
  obtain ⟨u, hu, hv, hn, he⟩ := hT R (by linarith)
  let T : AtomicTrial R K := ⟨u, hu, hv, hn, he⟩
  let G : IonProductGap := ⟨R, K, hR, T, fun g hD _ hf =>
    T.ion_uniform_smooth g hR hK hC h1 h2 h3 hcut hD hf⟩
  refine ⟨G, fun {D} g hD {f} {df} hf ho => ?_⟩
  let J := (Finset.univ : Finset (Fin 2 → Fin 3)).filter Function.Injective
  have hJ (a : Fin 2 → Fin 3) (ha : a ∉ J) : ¬Function.Injective a := by
    simpa [J] using ha
  have h := T.ion_h1_lower g J
    (fun w hw => T.ion_uniform_smooth_on g J hJ hR hK hC h1 h2 h3 hcut hD hw) hf
  have hzero : T.ionProjectionMassOn g J f = 0 := by
    unfold AtomicTrial.ionProjectionMassOn
    apply Finset.sum_eq_zero
    intro a ha
    have hai : Function.Injective a := (Finset.mem_filter.mp ha).2
    have hzero : (∫ x, ⟪T.ionProduct g a x, f x⟫_ℂ) = 0 := ho ⟨a, hai⟩
    rw [hzero, norm_zero]
    norm_num
  rw [hzero, mul_zero, add_zero] at h
  exact h

theorem exists_ionProductGap : Nonempty IonProductGap :=
  ⟨exists_ionProductGap_distinct.choose⟩

namespace IonProductGap

variable (G : IonProductGap) {D : ℝ} (g : EquilateralTrimer D)

def margin : ℝ := 1 / (16 * G.R)

theorem margin_pos : 0 < G.margin := by
  unfold margin
  have := G.radius
  positivity

/-- The exact scalar coercivity used by finite-dimensional spectral counting. -/
theorem offProducts (hD : 384 * G.R ≤ D) {f : Config 2 → ℂ}
    {df : Fin 2 × Fin 3 → Config 2 → ℂ} (hf : HasH1Gradient f df)
    (ho : ∀ a : Fin 2 → Fin 3, (∫ x, ⟪G.trial.ionProduct g a x, f x⟫_ℂ) = 0) :
    (-1 + G.margin) * (∫ x, ‖f x‖ ^ 2) ≤ energyForm g.molecule f df := by
  have h := G.trial.ion_h1_lower g Finset.univ (G.smooth g hD) hf
  simpa only [margin, AtomicTrial.ionProjectionMass, AtomicTrial.ionProjectionMassOn, ho, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, mul_zero, add_zero] using h

/-- The scalar product-space floor applies to the full antisymmetric
two-electron State by summing its spin components. -/
theorem stateOffProducts (hD : 384 * G.R ≤ D) (s : State g.molecule 2)
    (ho : ∀ σ (a : Fin 2 → Fin 3),
      (∫ x, ⟪G.trial.ionProduct g a x, s.ψ σ x⟫_ℂ) = 0) :
    (-1 + G.margin) * s.normSq ≤ s.energy := by
  rw [s.energy_eq, State.normSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun σ _ => G.offProducts g hD (s.hasH1Gradient σ) (ho σ)

/-- For large separation the floor on the exact product complement lies
above the actual physical ionic ground energy by the same fixed margin. -/
theorem stateOffProducts_aboveGround :
    ∃ D₀ ≥ 384 * G.R, ∀ D ≥ D₀, ∀ (g : EquilateralTrimer D)
      (ion s : State g.molecule 2), ion.IsGround →
      (∀ σ (a : Fin 2 → Fin 3), (∫ x, ⟪G.trial.ionProduct g a x, s.ψ σ x⟫_ℂ) = 0) →
      (ion.energy + G.margin) * s.normSq ≤ s.energy := by
  obtain ⟨D₁, hD₁, hE⟩ := low_sector_upper (ε := 1) (by norm_num)
  refine ⟨max (384 * G.R) D₁, le_max_left _ _, fun D hD g ion s hi ho => ?_⟩
  have hz := (hE D ((le_max_right _ _).trans hD) g).1
  rw [← hi.2, EReal.coe_le_coe_iff] at hz
  have hDpos : 0 < D := hD₁.trans_le ((le_max_right _ _).trans hD)
  have he : ion.energy ≤ -1 := by
    rw [show (3:ℝ) / D = 3 * (1 / D) by ring] at hz
    linarith only [hz, show 0 ≤ 1 / D by positivity]
  have hn : 0 ≤ s.normSq := by
    change 0 ≤ ∑ σ, ∫ x, ‖s.ψ σ x‖ ^ 2
    positivity
  exact (mul_le_mul_of_nonneg_right (add_le_add_left he _) hn).trans
    (G.stateOffProducts g ((le_max_left _ _).trans hD) s ho)

end IonProductGap

end MolecularGround.Fractional.Trimer
