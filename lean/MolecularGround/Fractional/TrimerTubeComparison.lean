module

public import MolecularGround.Fractional.TrimerTubeDerivative

/-! Test the backward physical semigroup against the moving Gaussian. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Tube

variable {mol : Molecule} {E : ℝ}

lemma test_nonpos {u V W : HeatSpace} {l : X → ℂ} {du : Fin 3 × Fin 3 → X → ℂ}
    (h : HasH2Laplacian u du l) (hv : V =ᵐ[volume] mol.shifted E u l)
    (hu : ∀ᵐ y, 0 ≤ (u y).re)
    {φ d : X → ℝ} (hφ : IsTest φ) (hw : W =ᵐ[volume] fun y => (d y : ℂ))
    (hd : ∀ y, d y - 1/2*Δ φ y + (mol.coulombEnergy y-E) * φ y ≤ 0) :
    (⟪hφ.toConfigLp ℂ,V⟫_ℂ + ⟪W,u⟫_ℂ).re ≤ 0 := by
  have hh : (∫ y, Δ φ y • u y - φ y • l y) = 0 := by
    rw [integral_sub (L2Limit.integrable_smul hφ.laplacian.memLp (Lp.memLp _))
      (L2Limit.integrable_smul hφ.memLp h.memLp_laplacian), h.weak _ hφ,sub_self]
  have hi := ((L2Limit.integrable_smul hφ.laplacian.memLp (Lp.memLp u)).sub
    (L2Limit.integrable_smul hφ.memLp h.memLp_laplacian)).smul (1/2:ℝ)
  have h₁ := L2Limit.integrable_smul hφ.memLp (Lp.memLp V)
  have h₂ := L2.integrable_inner (𝕜 := ℂ) W u
  rw [hφ.inner_toConfigLp .rfl,L2.inner_def,← integral_add h₁ h₂]
  have he : ((1/2:ℝ) • (∫ y, Δ φ y • u y - φ y • l y)) = 0 := by rw [hh,smul_zero]
  rw [← sub_zero (∫ y, φ y • V y + ⟪W y,u y⟫_ℂ),← he,← integral_smul]
  erw [
    ← integral_sub (h₁.add h₂) hi]
  have hs := integral_re ((h₁.add h₂).sub hi)
  simp only [RCLike.re_to_complex] at hs
  erw [← hs]
  refine integral_nonpos_of_ae ?_
  filter_upwards [hu,hv,hw] with y hy hy' hy''
  change ((φ y • V y + ⟪W y,u y⟫_ℂ - (1/2:ℝ) • (Δ φ y • u y - φ y • l y))).re ≤ 0
  rw [hy',hy'',Molecule.shifted,RCLike.inner_apply]
  simp only [Complex.conj_ofReal,Complex.add_re,Complex.sub_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  linarith only [mul_nonpos_of_nonpos_of_nonneg (hd y) hy]

variable {x : X} {R T : ℝ} {P : Path x R T} (H : HeatResolvent mol)

def pairing (E : ℝ) (P : Path x R T) (f : HeatSpace) (t : ℝ) : ℝ :=
  (⟪P.test t,H.evolution E (T-t) f⟫_ℂ).re

theorem pairing_deriv (hP : Smooth P) (hE : -301/200 ≤ E)
    {f : HeatSpace} {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) T)
    (hpos : ∀ᵐ y, 0 ≤ (H.evolution E (T-t) f y).re) :
    ∃ d, HasDerivAt (pairing H E P f) d t ∧ d ≤ 0 := by
  obtain ⟨V,G,l,hu,hv,hder⟩ := H.evolution_strong E f (sub_pos.mpr ht.2)
  obtain ⟨W,hw,hw'⟩ := test_deriv hP ht.1
  have hd : HasDerivAt (fun r => H.evolution E (T-r) f) V t := by
    exact (hder.comp_const_sub T t).congr_deriv (neg_neg _)
  have hi := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hw.inner ℂ hd)
  refine ⟨_,hi,?_⟩
  apply test_nonpos hu hv hpos (wave_test x t (show 0 < R by linarith [P.radius]) P.center) hw'
  intro y
  obtain ⟨d,hd',hle⟩ := subsolution y mol P ⟨ht.1,ht.2.le⟩ hE
  rw [(speed_deriv hP ht.1 y).unique hd']
  exact hle

theorem backward_comparison (hP : Smooth P) (hE : -301/200 ≤ E)
    {f : HeatSpace} (hpos : ∀ s ∈ Set.Ioo (0:ℝ) T, ∀ᵐ y, 0 ≤ (H.evolution E s f y).re)
    {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) T) :
    (⟪P.test T,f⟫_ℂ).re ≤ pairing H E P f t := by
  have hc : ContinuousOn (pairing H E P f) (Set.Icc t T) := by
    have ha : ContinuousOn P.test (Set.Icc t T) :=
      fun s hs => (test_deriv hP (ht.1.trans_le hs.1)).choose_spec.1.continuousAt.continuousWithinAt
    have hb := (H.evolution_continuous E f).comp
      (f := fun s => T-s) (s := Set.Icc t T) (by fun_prop) (fun s hs => sub_nonneg.mpr hs.2)
    exact Complex.continuous_re.comp_continuousOn (ha.inner (𝕜 := ℂ) hb)
  have hd (s : ℝ) (hs : s ∈ interior (Set.Icc t T)) :
      ∃ d, HasDerivAt (pairing H E P f) d s ∧ d ≤ 0 := by
    rw [interior_Icc] at hs
    have hp := ht.1.trans hs.1
    exact pairing_deriv H hP hE ⟨hp,hs.2⟩ (hpos _ ⟨sub_pos.mpr hs.2,sub_lt_self _ hp⟩)
  have h : AntitoneOn (pairing H E P f) (Set.Icc t T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
      (fun s hs => (hd s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).choose_spec.1.deriv.trans_le (hd s hs).choose_spec.2)
  simpa only [pairing,sub_self,H.evolution_zero] using
    h (Set.left_mem_Icc.mpr ht.2) (Set.right_mem_Icc.mpr ht.2) ht.2

end MolecularGround.Fractional.Trimer.Tube
