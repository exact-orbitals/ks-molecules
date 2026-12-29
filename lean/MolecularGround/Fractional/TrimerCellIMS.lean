module

public import MolecularGround.Fractional.TrimerCellGap

/-! Nine binary IMS cuts of the three-electron scalar form. -/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open Hydrogen

variable {D R K B : ℝ} {f : Config 3 → ℂ} {θ : Config 3 → ℝ}

private lemma split_grad (hf : IsTest f) (hθ : ContDiff ℝ ∞ θ) (i : Fin 3 × Fin 3) (x : Config 3) :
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

private def excess (s : ℝ) (f : Config 3 → ℂ) (x : Config 3) :=
  1/2 * ∑ i, ‖partialDeriv i f x‖^2 + g.molecule.coulombEnergy x * ‖f x‖^2 - s * ‖f x‖^2

private lemma excess_int (hf : IsTest f) (s : ℝ) : Integrable (excess g s f) :=
  (hf.hasH1Gradient.integrable_kinetic.add (hf.hasH1Gradient.integrable_coulomb _)).sub
    (hf.hasH1Gradient.integrable_sq.const_mul s)

private lemma excess_eq (hf : IsTest f) (s : ℝ) :
    (∫ x, excess g s f x) =
      energyForm g.molecule f (fun i => partialDeriv i f) - s * ∫ x, ‖f x‖^2 := by
  unfold excess energyForm
  erw [integral_sub (hf.hasH1Gradient.integrable_kinetic.add (hf.hasH1Gradient.integrable_coulomb _))
    (hf.hasH1Gradient.integrable_sq.const_mul s),integral_const_mul]
  rfl

private lemma split_ims (hf : IsTest f) (hθ : ContDiff ℝ ∞ θ)
    (hb : ∀ x, ∑ i, (partialDeriv i θ x)^2 ≤ B) (s : ℝ) :
    (∫ x, excess g s (fun y => Real.cos (θ y) • f y) x) +
    (∫ x, excess g s (fun y => Real.sin (θ y) • f y) x) ≤
      ∫ x, excess g (s-B/2) f x := by
  have hc := excess_int g (hf.smul (Real.contDiff_cos.comp hθ)) s
  have hs := excess_int g (hf.smul (Real.contDiff_sin.comp hθ)) s
  erw [← integral_add hc hs]
  refine integral_mono (hc.add hs) (excess_int g hf _) fun x => ?_
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => split_grad hf hθ i x
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul] at h
  simp only [Function.comp_apply,excess,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linear_combination h/2 + (mul_le_mul_of_nonneg_right (hb x) (sq_nonneg ‖f x‖))/2 +
    (g.molecule.coulombEnergy x - s) * ‖f x‖ ^ 2 * Real.sin_sq_add_cos_sq (θ x)

private lemma lift_grad {η : R3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hb : ∀ x, ∑ i, (partialDeriv i η x)^2 ≤ B) (j : Fin 3) (x : Config 3) :
    (∑ i, partialDeriv i (fun y : Config 3 => η (pos y j)) x ^ 2) ≤ B := by
  simp only [partialDeriv_comp_pos hη,Fintype.sum_prod_type,ite_pow,
    zero_pow (by decide : 2 ≠ 0),← Finset.ite_sum_zero]
  simpa using hb (pos x j)

namespace AtomicTrial
variable (T : AtomicTrial R K)

def projectionMass (f : Config 3 → ℂ) :=
  ∑ π : Equiv.Perm (Fin 3), ‖∫ x, ⟪T.product g π x,f x⟫_ℂ‖^2

private lemma split_mass {η : R3 → ℝ} (i j : Fin 3) (hD : 3*R ≤ D)
    (h₀ : ∀ y, dist y (g.position j) ≤ R → η y = 0)
    (h₁ : ∀ y, 2*R ≤ dist y (g.position j) → η y = Real.pi/2) :
    T.projectionMass g (fun x => Real.cos (η (pos x i)) • f x) +
    T.projectionMass g (fun x => Real.sin (η (pos x i)) • f x) = T.projectionMass g f := by
  unfold projectionMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  let p := T.product g π
  let t : ℝ := if π i = j then 0 else Real.pi/2
  have he (x : Config 3) (hx : p x ≠ 0) : η (pos x i) = t := by
    have hh := T.product_support g π hx i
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
      (∫ x, ⟪T.product g π x,F (η (pos x i)) • f x⟫_ℂ) =
        F t • (∫ x, ⟪T.product g π x,f x⟫_ℂ) := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : T.product g π x = 0
    · simp [h]
    dsimp only
    rw [he x h]
    simp [RCLike.inner_apply,Complex.real_smul,mul_assoc]
  rw [hi Real.cos,hi Real.sin]
  simp only [t]
  split <;> simp

private def resolved (R : ℝ) (f : Config 3 → ℂ) (p : Fin 3 × Fin 3) :=
  (∀ x, f x ≠ 0 → dist (pos x p.1) (g.position p.2) < 2*R) ∨
  (∀ x, f x ≠ 0 → R ≤ dist (pos x p.1) (g.position p.2))

private lemma resolved_mono {p : Fin 3 × Fin 3} (h : resolved g R f p)
    (a : Config 3 → ℝ) : resolved g R (fun x => a x • f x) p := by
  rcases h with h|h
  · exact Or.inl fun x hx => h x (fun he => hx (by simp [he]))
  · exact Or.inr fun x hx => h x (fun he => hx (by simp [he]))

private lemma inner_cell_gap (hf : IsTest f) (a : Fin 3 → Fin 3) (hR : 0 < R) (hD : 2*(2*R) ≤ D)
    (hs : OnCell g a (2*R) f) (hK : 0 ≤ K) (hsmall : 8 * (K/R^2) ≤ atomicGap) :
    atomicGap / 4 * ((∫ x, ‖f x‖^2) - ‖∫ x, ⟪T.product g a x,f x⟫_ℂ‖^2) ≤
      energyForm g.molecule f (fun i => partialDeriv i f) +
        (3/2 + 6*(K/R^2) + 12/D) * ∫ x, ‖f x‖ ^ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (product_projection_le
    (b := fun i => T.site (g.position (a i))) (fun _ => T.site_mem _) (fun _ => T.site_norm _) hf.memLp)
    (div_nonneg atomicGap_pos.le (by norm_num))) ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => T.site_loss hf (g.position (a i)) i hK hsmall)).trans ?_
  refine (cell_compare g hf a (by positivity) hD hs _ 0 (ae_of_all _ (fun x _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity))).trans_eq ?_
  ring

set_option maxHeartbeats 600000 in
private lemma terminal (hf : IsTest f) (hR : 0 < R) (hD : 4*R ≤ D) (hK : 0 ≤ K)
    (hsmall : 8 * (K/R^2) ≤ atomicGap)
    (hshift : ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) (1/2 + 1/(16*R)))
    {A : ℝ} (hs : A ≤ -3/2 + atomicGap/4 - 6*(K/R^2) - 12/D)
    (hr : A ≤ -3/2 - 12/D + 1/(2*(2*R)))
    (he : A ≤ -3*(1/2 + 1/(16*R)) + 1/(2*R))
    (h : ∀ p, resolved g R f p) :
    0 ≤ (∫ x, excess g A f x) + atomicGap/4 * T.projectionMass g f := by
  rw [excess_eq g hf]
  have hm : 0 ≤ ∫ x, ‖f x‖^2 := integral_nonneg fun _ => sq_nonneg _
  have hp := div_nonneg atomicGap_pos.le (by norm_num : (0:ℝ) ≤ 4)
  have h₀ : 0 ≤ atomicGap/4 * T.projectionMass g f :=
    mul_nonneg hp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases hnear : ∀ i, ∃ j, ∀ x, f x ≠ 0 → dist (pos x i) (g.position j) < 2*R
  · choose a ha using hnear
    have hcell : OnCell g a (2*R) f := fun x hx i => ha i x hx
    have hd : 2*(2*R) ≤ D := by linarith
    by_cases hinj : Function.Injective a
    · let π := Equiv.ofBijective a (Finite.injective_iff_bijective.mp hinj)
      have hmass : ‖∫ x, ⟪T.product g a x,f x⟫_ℂ‖^2 ≤ T.projectionMass g f := by
        unfold projectionMass
        change ‖∫ x, ⟪T.product g π x,f x⟫_ℂ‖^2 ≤ _
        exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin 3) =>
          ‖∫ x, ⟪T.product g σ x,f x⟫_ℂ‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ π)
      linarith [T.inner_cell_gap g hf a hR hd hcell hK hsmall,
        mul_le_mul_of_nonneg_right hs hm,mul_le_mul_of_nonneg_left hmass hp]
    · linarith [repeated_cell_gap g hf a (by positivity) hd hcell hinj,
        mul_le_mul_of_nonneg_right hr hm]
  · push Not at hnear
    obtain ⟨i,hi⟩ := hnear
    have ho : ∀ x, f x ≠ 0 → ∃ j, pos x j ∈ exterior g R := by
      intro x hx
      refine ⟨i,fun j => ?_⟩
      rcases h (i,j) with h1|h1
      · obtain ⟨y,hy,hy'⟩ := hi j
        exact (hy'.not_gt (h1 y hy)).elim
      exact h1 x hx
    linarith [exterior_cell_gap g hf (by positivity) hshift ho, mul_le_mul_of_nonneg_right he hm]

private lemma branch {A : ℝ} (hD : 3*R ≤ D)
    (hcut : ∀ j, ∃ η : R3 → ℝ, ContDiff ℝ ∞ η ∧
      (∀ x, dist x (g.position j) ≤ R → η x = 0) ∧
      (∀ x, 2*R ≤ dist x (g.position j) → η x = Real.pi/2) ∧
      ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ B)
    (hend : ∀ u, IsTest u → (∀ p, resolved g R u p) →
      0 ≤ (∫ x, excess g A u x) + atomicGap/4 * T.projectionMass g u)
    (S : Finset (Fin 3 × Fin 3)) (hf : IsTest f)
    (h : ∀ p ∉ S, resolved g R f p) :
    0 ≤ (∫ x, excess g (A - S.card*(B/2)) f x) + atomicGap/4 * T.projectionMass g f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using hend f hf (fun p => h p (by simp))
  | @insert p S hp ih =>
    obtain ⟨η,hη,h₀,h₁,hb⟩ := hcut p.2
    let a := fun x : Config 3 => η (pos x p.1)
    have ha : ContDiff ℝ ∞ a := contDiff_comp_pos hη p.1
    let c (x : Config 3) := Real.cos (a x) • f x
    let w (x : Config 3) := Real.sin (a x) • f x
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
      exact resolved_mono g (h q (by simp [he,hq])) (fun x => Real.cos (a x)))
    have hw' := ih hw (by
      intro q hq
      by_cases he : q = p
      · subst q
        right
        intro x hx
        by_contra! hn
        exact hx (by simp [w,a,h₀ _ hn.le])
      exact resolved_mono g (h q (by simp [he,hq])) (fun x => Real.sin (a x)))
    let s := A - S.card*(B/2)
    have he : T.projectionMass g c + T.projectionMass g w = T.projectionMass g f :=
      T.split_mass g p.1 p.2 hD h₀ h₁
    have hi : (∫ x, excess g s c x) + (∫ x, excess g s w x) ≤
        ∫ x, excess g (s-B/2) f x := split_ims g hf ha (lift_grad hη hb p.1) s
    rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one,
      show A - (S.card + 1 : ℝ)*(B/2) = s-B/2 by unfold s; ring,← he]
    unfold s at *
    linarith only [hc',hw',hi]

theorem smooth_lower (hf : IsTest f) (hR : 0 < R) (hD : 4*R ≤ D) (hK : 0 ≤ K)
    (hsmall : 8 * (K/R^2) ≤ atomicGap)
    (hshift : ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) (1/2 + 1/(16*R)))
    {A : ℝ} (hs : A ≤ -3/2 + atomicGap/4 - 6*(K/R^2) - 12/D)
    (hr : A ≤ -3/2 - 12/D + 1/(2*(2*R)))
    (he : A ≤ -3*(1/2 + 1/(16*R)) + 1/(2*R))
    (hcut : ∀ j, ∃ η : R3 → ℝ, ContDiff ℝ ∞ η ∧
      (∀ x, dist x (g.position j) ≤ R → η x = 0) ∧
      (∀ x, 2*R ≤ dist x (g.position j) → η x = Real.pi/2) ∧
      ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ B) :
    (A - 9*(B/2)) * (∫ x, ‖f x‖^2) ≤ energyForm g.molecule f (fun i => partialDeriv i f) +
      atomicGap/4 * T.projectionMass g f := by
  have h := T.branch g (by linarith) hcut
    (fun _ hu => T.terminal g hu hR hD hK hsmall hshift hs hr he) Finset.univ hf (by simp)
  rw [excess_eq g hf,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at h
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at h
  linarith

end AtomicTrial

end MolecularGround.Fractional.Trimer
