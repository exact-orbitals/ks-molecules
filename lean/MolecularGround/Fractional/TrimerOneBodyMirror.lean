module

public import MolecularGround.Fractional.TrimerMirrorGround
public import MolecularGround.Fractional.PhysicalStationaryFockRepresentation

/-! Reflection of the closed one-body form and of a real-trace ground
matrix. The molecular inverse of a mirror invariant density is even. -/

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

namespace EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

private def mirrorLinear : R3 ≃ₗᵢ[ℝ] R3 :=
  (ℝ ∙ (g.position 2 - g.position 1))ᗮ.reflection

private theorem reflect_affine_oneBody (x : R3) : g.reflect x =
    g.mirrorLinear (x - g.position 1) + g.position 2 := by
  unfold reflect mirrorLinear
  dsimp only
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    real_inner_comm, two_smul, sub_smul, one_smul, mul_div_assoc, two_mul, add_smul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  abel_nf

/-- The same physical reflection as a measurable isometric equivalence. -/
def oneBodyMirror : R3 ≃ᵢ R3 where
  toEquiv := ⟨g.reflect, g.reflect, g.reflect_involutive, g.reflect_involutive⟩
  isometry_toFun := Isometry.of_dist_eq g.reflect_dist

theorem oneBodyMirror_measurePreserving : MeasurePreserving g.reflect volume volume := by
  have h := (measurePreserving_add_right volume (g.position 2)).comp
    (g.mirrorLinear.measurePreserving.comp (measurePreserving_add_right volume (-g.position 1)))
  simpa only [Function.comp_def, ← sub_eq_add_neg, ← g.reflect_affine_oneBody] using h

private theorem mirror_fderiv (x : R3) : HasFDerivAt g.reflect (g.mirrorLinear : R3 →L[ℝ] R3) x := by
  have h : g.reflect = fun y => g.mirrorLinear y + (g.position 2 - g.mirrorLinear (g.position 1)) := by
    funext y
    rw [g.reflect_affine_oneBody, map_sub]
    abel
  rw [h]
  exact (g.mirrorLinear : R3 →L[ℝ] R3).hasFDerivAt.add_const _

private theorem isTest_reflect {f : R3 → ℂ} (h : IsTest f) : IsTest (f ∘ g.reflect) := by
  refine ⟨h.smooth.comp ?_, h.compact.comp_homeomorph g.oneBodyMirror.toHomeomorph⟩
  have he : g.reflect = fun y => g.mirrorLinear (y - g.position 1) + g.position 2 :=
    funext g.reflect_affine_oneBody
  rw [he]
  exact (g.mirrorLinear.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const

private lemma mirror_rotate_sq_real (T : R3 ≃ₗᵢ[ℝ] R3) (v : Fin 3 → ℝ) :
    ∑ i, (∑ j, T (EuclideanSpace.single i 1) j * v j)^2 = ∑ j, v j ^ 2 := by
  let x : R3 := WithLp.toLp 2 v
  have h (i : Fin 3) : ∑ j, T (EuclideanSpace.single i 1) j * v j = T.symm x i := by
    have he := T.inner_map_eq_flip (EuclideanSpace.single i 1) x
    rw [EuclideanSpace.inner_single_left] at he
    simpa [PiLp.inner_apply, Real.inner_apply, x, mul_comm] using he
  simp only [h, ← EuclideanSpace.real_norm_sq_eq, T.symm.norm_map]
  rfl

private lemma mirror_rotate_sq (T : R3 ≃ₗᵢ[ℝ] R3) (v : Fin 3 → ℂ) :
    ∑ i, ‖∑ j, T (EuclideanSpace.single i 1) j • v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  have h (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [h, Complex.re_sum, Complex.im_sum, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [mirror_rotate_sq_real T (fun j => (v j).re), mirror_rotate_sq_real T (fun j => (v j).im)]

theorem potentialForm_reflect (v : R3 → ℝ) {f : R3 → ℂ} (h : IsTest f) :
    potentialForm (v ∘ g.reflect) (f ∘ g.reflect) = potentialForm v f := by
  have hgrad i x : partialDeriv i (f ∘ g.reflect) x =
      ∑ j, g.mirrorLinear (EuclideanSpace.single i 1) j • partialDeriv j f (g.reflect x) := by
    have hd := ((h.smooth.differentiable (by simp) (g.reflect x)).hasFDerivAt.comp x
      (g.mirror_fderiv x)).fderiv
    rw [partialDeriv, hd, ContinuousLinearMap.comp_apply]
    exact fderiv_apply_eq_sum f (g.reflect x) (g.mirrorLinear (EuclideanSpace.single i 1))
  have he (x : R3) : ∑ i, ‖partialDeriv i (f ∘ g.reflect) x‖ ^ 2 =
      ∑ i, ‖partialDeriv i f (g.reflect x)‖ ^ 2 := by
    simp_rw [hgrad]
    exact mirror_rotate_sq g.mirrorLinear _
  unfold potentialForm
  simp_rw [he, Function.comp_apply]
  have mp := g.oneBodyMirror_measurePreserving
  have emb := g.oneBodyMirror.toHomeomorph.measurableEmbedding
  rw [mp.integral_comp emb (fun x => ∑ i, ‖partialDeriv i f x‖ ^ 2),
    mp.integral_comp emb (fun x => v x * ‖f x‖ ^ 2)]

private theorem eLpNorm_reflect (f : R3 → ℂ) : eLpNorm (f ∘ g.reflect) 2 volume = eLpNorm f 2 volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · exact eLpNorm_comp_measurePreserving hf g.oneBodyMirror_measurePreserving
  · have hf' : ¬ AEStronglyMeasurable (f ∘ g.reflect) volume :=
      mt (g.oneBodyMirror_measurePreserving.aestronglyMeasurable_comp_iff
        g.oneBodyMirror.toHomeomorph.measurableEmbedding).mp hf
    simp [eLpNorm, hf, hf']

private theorem tendstoL2_reflect {u : ℕ → R3 → ℂ} {f : R3 → ℂ} (h : TendstoL2 u f) :
    TendstoL2 (fun k => u k ∘ g.reflect) (f ∘ g.reflect) := by
  unfold TendstoL2 at *
  exact h.congr fun k => (g.eLpNorm_reflect (u k - f)).symm

private theorem cauchy_reflect {u : ℕ → R3 → ℂ} {v : R3 → ℝ} (h : IsFormCauchy v u) :
    IsFormCauchy (v ∘ g.reflect) (fun k => u k ∘ g.reflect) := by
  refine ⟨fun k => g.isTest_reflect (h.1 k), h.2.congr fun p => ?_⟩
  exact (g.potentialForm_reflect v (isTest_sub (h.1 p.1) (h.1 p.2))).symm

theorem closedForm_reflect {v : R3 → ℝ} {f : R3 → ℂ} {E : ℝ} (h : HasClosedFormValue v f E) :
    HasClosedFormValue (v ∘ g.reflect) (f ∘ g.reflect) E := by
  obtain ⟨u, hu, hnorm, hE⟩ := h
  exact ⟨fun k => u k ∘ g.reflect, g.cauchy_reflect hu, g.tendstoL2_reflect hnorm,
    hE.congr fun k => (g.potentialForm_reflect v (hu.1 k)).symm⟩

private theorem reflect_twice (α : Type*) (f : R3 → α) : (f ∘ g.reflect) ∘ g.reflect = f := by
  funext x
  simp [Function.comp_apply, g.reflect_involutive]

theorem closable_reflect {v : R3 → ℝ} (hv : InClosableClass ℂ v) :
    InClosableClass ℂ (v ∘ g.reflect) := by
  constructor
  · rw [locallyIntegrable_iff]
    intro K hK
    exact (g.oneBodyMirror_measurePreserving.integrableOn_image
      g.oneBodyMirror.toHomeomorph.measurableEmbedding).mp
      (hv.locallyIntegrable.integrableOn_isCompact (hK.image g.oneBodyMirror.continuous))
  · obtain ⟨c, hc⟩ := hv.bddBelow
    refine ⟨c, fun f hf => ?_⟩
    have he := hc (f ∘ g.reflect) (g.isTest_reflect hf)
    rw [← g.potentialForm_reflect v (g.isTest_reflect hf), g.reflect_twice ℂ f] at he
    simp only [Function.comp_apply] at he
    rw [g.oneBodyMirror_measurePreserving.integral_comp g.oneBodyMirror.toHomeomorph.measurableEmbedding
      (fun x => ‖f x‖ ^ 2)] at he
    exact he
  · intro f hf hzero
    have hf' := g.cauchy_reflect hf
    have hzero' := g.tendstoL2_reflect hzero
    rw [g.reflect_twice ℝ v] at hf'
    have he := hv.closable _ hf' hzero'
    exact he.congr fun k => by
      rw [← g.potentialForm_reflect v (g.isTest_reflect (hf.1 k)), g.reflect_twice ℂ (f k)]

/-- Pull back a capped matrix and leave all occupations unchanged. -/
def reflectMatrix {N : ℝ} (γ : DensityMatrix ℂ N) : DensityMatrix ℂ N where
  orbital i := γ.orbital i ∘ g.reflect
  occupation := γ.occupation
  memLp i hi := (γ.memLp i hi).comp_measurePreserving g.oneBodyMirror_measurePreserving
  orthonormal i j hi hj := by
    simp only [Function.comp_apply]
    rw [g.oneBodyMirror_measurePreserving.integral_comp g.oneBodyMirror.toHomeomorph.measurableEmbedding
      (fun x => inner ℂ (γ.orbital i x) (γ.orbital j x))]
    exact γ.orthonormal i j hi hj
  occupation_nonneg := γ.occupation_nonneg
  occupation_le_two := γ.occupation_le_two
  trace := γ.trace

theorem reflectMatrix_density {N : ℝ} {γ : DensityMatrix ℂ N} {ρ : R3 → ℝ}
    (h : γ.HasDensity ρ) : (g.reflectMatrix γ).HasDensity (ρ ∘ g.reflect) :=
  g.oneBodyMirror_measurePreserving.quasiMeasurePreserving.ae h

theorem reflectMatrix_energy {N E : ℝ} {γ : DensityMatrix ℂ N} {v : R3 → ℝ}
    (h : γ.HasEnergy v E) : (g.reflectMatrix γ).HasEnergy (v ∘ g.reflect) E := by
  obtain ⟨e, he, hsum⟩ := h
  exact ⟨e, fun i hi => g.closedForm_reflect (he i hi), hsum⟩

theorem reflectMatrix_ground {N : ℝ} {γ : DensityMatrix ℂ N} {v : R3 → ℝ}
    (h : γ.IsGround v) : (g.reflectMatrix γ).IsGround (v ∘ g.reflect) := by
  obtain ⟨E, he, hmin⟩ := h
  refine ⟨E, g.reflectMatrix_energy he, fun Y E' hY => ?_⟩
  have hY' := g.reflectMatrix_energy hY
  rw [g.reflect_twice ℝ v] at hY'
  exact hmin _ _ hY'

/-- Mirror symmetry of the density forces equality of its unique
representing potential with its reflection, in the original gauge. -/
theorem inverse_even_of_ae_density {N : ℝ} {ρ v : R3 → ℝ}
    {γ : DensityMatrix ℂ N} (hv : InClosableClass ℂ v) (hg : γ.IsGround v) (hd : γ.HasDensity ρ)
    (hρ : ρ ∘ g.reflect =ᵐ[volume] ρ)
    (hunique : ∀ w, InClosableClass ℂ w → ∀ Y : DensityMatrix ℂ N,
      Y.HasDensity ρ → Y.IsGround w → ∃ c : ℝ, w =ᵐ[volume] fun x => v x + c) :
    v ∘ g.reflect =ᵐ[volume] v := by
  have hRd : (g.reflectMatrix γ).HasDensity ρ := by
    filter_upwards [g.reflectMatrix_density hd, hρ] with x hsum hx
    rwa [← hx]
  obtain ⟨c, hc⟩ := hunique (v ∘ g.reflect) (g.closable_reflect hv)
    (g.reflectMatrix γ) hRd (g.reflectMatrix_ground hg)
  have hr := g.oneBodyMirror_measurePreserving.quasiMeasurePreserving.ae hc
  have hc0 : c = 0 := by
    obtain ⟨x, hcx, hrx⟩ := (hc.and hr).exists
    change v (g.reflect x) = v x + c at hcx
    change v (g.reflect (g.reflect x)) = v (g.reflect x) + c at hrx
    rw [g.reflect_involutive, hcx] at hrx
    linarith
  simpa [hc0] using hc

private theorem closedForm_congr_potential {v w : R3 → ℝ} {f : R3 → ℂ} {E : ℝ}
    (hv : v =ᵐ[volume] w) (h : HasClosedFormValue v f E) : HasClosedFormValue w f E := by
  have he (g : R3 → ℂ) : potentialForm v g = potentialForm w g := by
    unfold potentialForm
    congr 1
    exact integral_congr_ae (hv.mono fun x hx => by change v x * _ = w x * _; rw [hx])
  obtain ⟨u, hu, hnorm, hE⟩ := h
  exact ⟨u, ⟨hu.1, hu.2.congr fun p => he _⟩, hnorm, hE.congr fun k => he _⟩

/-- Reflection of an eigenvector equation in the closed form. -/
theorem formEigenvector_reflect {v : R3 → ℝ} {u : R3 → ℂ} {E : ℝ}
    (h : IsFormEigenvector v u E) : IsFormEigenvector (v ∘ g.reflect) (u ∘ g.reflect) E := by
  refine ⟨g.closedForm_reflect h.1, fun f hf => ?_⟩
  obtain ⟨p, m, hp, hm, he⟩ := h.2 _ (g.isTest_reflect hf)
  have hp' : HasClosedFormValue (v ∘ g.reflect) (u ∘ g.reflect + f) p := by
    have hp' := g.closedForm_reflect hp
    change HasClosedFormValue (v ∘ g.reflect) ((u ∘ g.reflect) + (f ∘ g.reflect) ∘ g.reflect) p at hp'
    rwa [g.reflect_twice ℂ f] at hp'
  have hm' : HasClosedFormValue (v ∘ g.reflect) (u ∘ g.reflect - f) m := by
    have hm' := g.closedForm_reflect hm
    change HasClosedFormValue (v ∘ g.reflect) ((u ∘ g.reflect) - (f ∘ g.reflect) ∘ g.reflect) m at hm'
    rwa [g.reflect_twice ℂ f] at hm'
  refine ⟨p, m, hp', hm', ?_⟩
  rw [he]
  congr 1
  simp only [Function.comp_apply]
  have hI := g.oneBodyMirror_measurePreserving.integral_comp
    g.oneBodyMirror.toHomeomorph.measurableEmbedding
    (fun x => (inner ℂ (u x) (f (g.reflect x))).re)
  simpa only [g.reflect_involutive] using hI.symm

/-- For a mirror-even potential the reflected orbital solves the same
closed-form eigenvector equation at the same energy. -/
theorem formEigenvector_reflect_of_even {v : R3 → ℝ} {u : R3 → ℂ} {E : ℝ}
    (hv : v ∘ g.reflect =ᵐ[volume] v) (h : IsFormEigenvector v u E) :
    IsFormEigenvector v (u ∘ g.reflect) E := by
  obtain ⟨hval, htest⟩ := g.formEigenvector_reflect h
  refine ⟨closedForm_congr_potential hv hval, fun f hf => ?_⟩
  obtain ⟨p, m, hp, hm, he⟩ := htest f hf
  exact ⟨p, m, closedForm_congr_potential hv hp, closedForm_congr_potential hv hm, he⟩

end EquilateralTrimer

end MolecularGround.Fractional
