module

public import MolecularGround.Fractional.TrimerNeutralOrderedTrial
public import MolecularGround.Fractional.TrimerBlockMotions
public import MolecularGround.Fractional.TrimerProductDifferential

/-! Exact spin and mirror symmetries of the localized even trial. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicTrial

variable {D R K : ℝ} (g : EquilateralTrimer D) (T : AtomicTrial R K)

private theorem evenSiteSign_swap (σ : Spins 3) :
    evenSiteSign (σ ∘ Motion.s) = -evenSiteSign σ := by
  revert σ
  decide +kernel

/-- The even trial respects Pauli exchange on the entire configuration space. -/
theorem evenOrderedTrial_exchange (τ : Equiv.Perm (Fin 3)) (σ : Spins 3) (x : Config 3) :
    evenOrderedTrial g T (permute τ x) (σ ∘ τ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * evenOrderedTrial g T x σ := by
  rw [evenOrderedTrial_expansion, evenOrderedTrial_expansion,
    ← Equiv.sum_comp (Equiv.mulRight τ) (fun p : Equiv.Perm (Fin 3) =>
      (T.product g p (permute τ x) * ((Equiv.Perm.sign p : ℤ) : ℂ) *
        (evenSiteSign ((σ ∘ τ) ∘ p.symm) : ℂ)) / (Real.sqrt 2 : ℝ))]
  simp_rw [show ∀ p : Equiv.Perm (Fin 3), (Equiv.mulRight τ) p = p * τ from fun _ => rfl]
  have h (p : Equiv.Perm (Fin 3)) :
      (σ ∘ τ) ∘ (p * τ).symm = σ ∘ p.symm := by
    funext i
    change σ (τ (τ.symm (p.symm i))) = σ (p.symm i)
    rw [Equiv.apply_symm_apply]
  have hp (p : Equiv.Perm (Fin 3)) :
      T.product g (p * τ : Equiv.Perm (Fin 3)) (permute τ x) = T.product g p x :=
    Equiv.prod_comp τ (fun i => T.site (g.position (p i)) (pos x i))
  rw [mul_left_comm (((Equiv.Perm.sign τ : ℤ) : ℂ)) (((1 / Real.sqrt 6 : ℝ) : ℂ))]
  apply congrArg (((1 / Real.sqrt 6 : ℝ) : ℂ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h,hp,map_mul,Units.val_mul,Int.cast_mul]
  ring

/-- The even trial is fixed by the actual nuclear mirror. -/
theorem evenOrderedTrial_mirror (hRadial : ∀ x y, ‖x‖ = ‖y‖ → T.u x = T.u y)
    (σ : Spins 3) (x : Config 3) :
    evenOrderedTrial g T (g.reflectConfig x) σ = evenOrderedTrial g T x σ := by
  rw [evenOrderedTrial_expansion,evenOrderedTrial_expansion,
    ← Equiv.sum_comp (Equiv.mulLeft Motion.s) (fun p : Equiv.Perm (Fin 3) =>
      (T.product g p (g.reflectConfig x) * ((Equiv.Perm.sign p : ℤ) : ℂ) *
        (evenSiteSign (σ ∘ p.symm) : ℂ)) / (Real.sqrt 2 : ℝ))]
  simp_rw [show ∀ p : Equiv.Perm (Fin 3), (Equiv.mulLeft Motion.s) p = Motion.s * p from fun _ => rfl]
  apply congrArg (((1 / Real.sqrt 6 : ℝ) : ℂ) * ·)
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : T.product g (Motion.s * p : Equiv.Perm (Fin 3)) (g.reflectConfig x) =
      T.product g p x := by
    unfold AtomicTrial.product cellProbe
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold AtomicTrial.site AtomicTrial.translate
    apply congrArg Complex.ofReal
    apply hRadial
    rw [← dist_eq_norm,← dist_eq_norm,show pos (g.reflectConfig x) i = g.reflect (pos x i) from rfl,
      Equiv.Perm.mul_apply]
    change dist (g.reflect (pos x i)) (g.position ((Equiv.swap 1 2) (p i))) = _
    rw [← g.reflect_position,g.reflect_dist]
  have hq : σ ∘ (Motion.s * p).symm = (σ ∘ p.symm) ∘ Motion.s := by
    funext i
    change σ (p.symm (Motion.s.symm i)) = σ (p.symm (Motion.s i))
    rfl
  have hs : Equiv.Perm.sign Motion.s = -1 :=
    Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)
  rw [hp,hq,evenSiteSign_swap,map_mul,hs]
  norm_num

/-- Pointwise real representatives are preserved by the trial construction. -/
theorem evenOrderedTrial_real (σ : Spins 3) (x : Config 3) :
    (evenOrderedTrial g T x σ).im = 0 := by
  rw [evenOrderedTrial_expansion]
  have h (p : Equiv.Perm (Fin 3)) : (T.product g p x).im = 0 := by
    unfold AtomicTrial.product cellProbe AtomicTrial.site
    rw [← Complex.ofReal_prod,Complex.ofReal_im]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,
    Complex.im_sum,Complex.div_im,Complex.intCast_im,h, mul_zero,sub_zero,zero_div,Finset.sum_const_zero]


/-- The ordered even trial occupies only the selected spin-projection sector. -/
theorem evenOrderedTrial_fixed_spin (σ : Spins 3)
    (hσ : (Finset.univ.filter fun i => σ i = 0).card ≠ 2) (x : Config 3) :
    evenOrderedTrial g T x σ = 0 := by
  have h : ∀ (σ : Spins 3) (p : Equiv.Perm (Fin 3)),
      (Finset.univ.filter fun i => σ i = 0).card ≠ 2 →
      evenSiteSign (σ ∘ p.symm) = 0 := by decide +kernel
  rw [evenOrderedTrial_expansion]
  simp only [h σ _ hσ,Int.cast_zero,mul_zero,zero_div,Finset.sum_const_zero]

set_option maxHeartbeats 800000 in
/-- Smooth compactness of the full spinor, including every tagged spin component. -/
theorem evenOrderedTrial_test : IsTest (evenOrderedTrial g T) := by
  let f (a : Fin 3 × Bool) := fun x => T.product g (siteOrder a) x • evenAssignmentAmplitude a
  have hf (a) : IsTest (f a) := by
    let L := (ContinuousLinearMap.toSpanSingleton ℂ (evenAssignmentAmplitude a)).restrictScalars ℝ
    have h : IsTest (T.product g (siteOrder a)) := AtomicProfile.siteProduct_test g T (siteOrder a)
    exact ⟨L.contDiff.comp h.smooth,h.compact.comp_left L.map_zero⟩
  have hTerm (i : Fin 3) : IsTest (fun x => f (i,false) x - f (i,true) x) :=
    ⟨(hf (i,false)).smooth.sub (hf (i,true)).smooth, (hf (i,false)).compact.sub (hf (i,true)).compact⟩
  have hSum : IsTest (fun x => ∑ i : Fin 3, (f (i,false) x - f (i,true) x)) := by
    simp_rw [Fin.sum_univ_three]
    exact ⟨((hTerm 0).smooth.add (hTerm 1).smooth).add (hTerm 2).smooth,
      ((hTerm 0).compact.add (hTerm 1).compact).add (hTerm 2).compact⟩
  change IsTest (fun x => (1 / Real.sqrt 6 : ℝ) • ∑ i : Fin 3, (f (i,false) x - f (i,true) x))
  exact ⟨hSum.smooth.const_smul (1 / Real.sqrt 6 : ℝ),hSum.compact.comp_left
    (g := fun v => (1 / Real.sqrt 6 : ℝ) • v) (smul_zero _)⟩

end MolecularGround.Fractional.Trimer.AtomicTrial
