module

public import MolecularGround.Analysis.ContinuumComplexSobolevProduct

/-! Bounded H¹ operator with exact weak gradient of a complex smooth
multiplier. This is the domain map needed for the phase-rotated test. -/

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ContDiff

@[expose] public noncomputable section
namespace MolecularGround


private theorem continuumSobolevMap_generic {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (hinj : Function.Injective (J none))
    (hnorm : ∀ u : H, ‖u‖^2=‖J none u‖^2+∑ i : Fin 3, ‖J (some i) u‖^2)
    (M : ContinuumL2 →L[ℂ] ContinuumL2) (D : Fin 3 → ContinuumL2 →L[ℂ] ContinuumL2)
    (C : ℝ) (hC : 0≤C) (hM : ‖M‖≤C) (hD : ∀ i, ‖D i‖≤C)
    (F : H → H)
    (hF0 : ∀ u, J none (F u)=M (J none u))
    (hFi : ∀ u i, J (some i) (F u)=M (J (some i) u)+D i (J none u)) :
    ∃ P : H →L[ℂ] H, ‖P‖≤4*C ∧ ∀ u, P u=F u := by
  let FL : H →ₗ[ℂ] H :=
    { toFun := F
      map_add' := fun u v => by
        apply hinj
        change J none (F (u+v))=J none (F u+F v)
        simp only [hF0,map_add]
      map_smul' := fun s u => by
        apply hinj
        change J none (F (s • u))=J none (s • F u)
        simp only [hF0,map_smul] }
  have hjet (u : H) (i : ContinuumJetIndex) :
      ‖J i u‖≤‖u‖ := by
    have hn := hnorm u
    cases i with
    | none => nlinarith [Finset.sum_nonneg (s:=(Finset.univ : Finset (Fin 3))) (fun j _ => sq_nonneg ‖J (some j) u‖),
        norm_nonneg (J none u),norm_nonneg u]
    | some i =>
      have hs := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => sq_nonneg ‖J (some j) u‖)
        (Finset.mem_univ i)
      nlinarith [norm_nonneg (J (some i) u),norm_nonneg u]
  have hF (u : H) : ‖FL u‖≤(4*C)*‖u‖ := by
    change ‖F u‖≤_
    have h0 : ‖J none (F u)‖≤C*‖u‖ := by
      rw [hF0]
      exact (M.le_opNorm _).trans (mul_le_mul hM (hjet u none) (norm_nonneg _) hC)
    have hi (i : Fin 3) : ‖J (some i) (F u)‖≤2*C*‖u‖ := by
      rw [hFi]
      have h1 := (M.le_opNorm (J (some i) u)).trans
        (mul_le_mul hM (hjet u (some i)) (norm_nonneg _) hC)
      have h2 := ((D i).le_opNorm (J none u)).trans
        (mul_le_mul (hD i) (hjet u none) (norm_nonneg _) hC)
      have h3 := norm_add_le (M (J (some i) u)) (D i (J none u))
      linarith
    have h0s := pow_le_pow_left₀ (norm_nonneg _) h0 2
    have his := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at his
    norm_num at his
    have hn := hnorm (F u)
    have hs : ‖F u‖^2≤((4*C)*‖u‖)^2 := by nlinarith only [h0s,his,hn,sq_nonneg (C*‖u‖)]
    exact le_of_sq_le_sq hs (by positivity)
  let P := FL.mkContinuous (4*C) hF
  exact ⟨P,LinearMap.mkContinuous_norm_le _ (by positivity) _,fun u => rfl⟩


set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem continuum_exists_sobolevMultiplier (a b : R3 → ℝ)
    (ha : IsBoundedSmooth a) (hb : IsBoundedSmooth b) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ x, ‖(a x:ℂ)+Complex.I*(b x:ℂ)‖≤C)
    (hderiv : ∀ i : Fin 3, ∀ x, ‖((partialDeriv i a x:ℝ):ℂ)+
      Complex.I*((partialDeriv i b x:ℝ):ℂ)‖≤C) :
    ∃ P : ContinuumH1 →L[ℂ] ContinuumH1, ‖P‖≤4*C ∧
      (∀ u, continuumH1Jet none (P u) =ᵐ[volume]
        (fun x => ((a x:ℂ)+Complex.I*(b x:ℂ))*continuumH1Jet none u x)) ∧
      (∀ u i, continuumH1Jet (some i) (P u) =ᵐ[volume]
        (fun x => ((a x:ℂ)+Complex.I*(b x:ℂ))*continuumH1Jet (some i) u x+
          (((partialDeriv i a x:ℝ):ℂ)+Complex.I*((partialDeriv i b x:ℝ):ℂ))*continuumH1Jet none u x)) := by
  let c : R3 → ℂ := fun x => (a x:ℂ)+Complex.I*(b x:ℂ)
  let dc : Fin 3 → R3 → ℂ := fun i x =>
    ((partialDeriv i a x:ℝ):ℂ)+Complex.I*((partialDeriv i b x:ℝ):ℂ)
  have hc : Measurable c := by
    dsimp [c]
    have h1 := ha.smooth.continuous.measurable
    have h2 := hb.smooth.continuous.measurable
    fun_prop
  have hdc (i : Fin 3) : Measurable (dc i) := by
    dsimp [dc]
    have h1 := (contDiff_partialDeriv ha.smooth i).continuous.measurable
    have h2 := (contDiff_partialDeriv hb.smooth i).continuous.measurable
    fun_prop
  let M := continuumBoundedMultiplier c C hC hc hbound
  let D := fun i => continuumBoundedMultiplier (dc i) C hC (hdc i) (hderiv i)
  have hM : ‖M‖≤C := continuumBoundedMultiplier_norm _ _ _ _ _
  have hD (i : Fin 3) : ‖D i‖≤C := continuumBoundedMultiplier_norm _ _ _ _ _
  let h (u : ContinuumH1) : HasH1Gradient (fun x => c x*continuumH1Jet none u x)
      (fun i x => c x*continuumH1Jet (some i) u x+dc i x*continuumH1Jet none u x) :=
    (hasH1Gradient_sobolevSpace u).mul_complex_parts ha hb
  let F : ContinuumH1 → ContinuumH1 := fun u => (h u).toSobolev
  have hF0 (u : ContinuumH1) : continuumH1Jet none (F u) = M (continuumH1Jet none u) := by
    apply Lp.ext
    exact (h u).memLp.coeFn_toLp.trans (continuumBoundedMultiplier_ae c C hC hc hbound _).symm
  have hFi (u : ContinuumH1) (i : Fin 3) :
      continuumH1Jet (some i) (F u) = M (continuumH1Jet (some i) u)+D i (continuumH1Jet none u) := by
    apply Lp.ext
    filter_upwards [(h u).memLp_gradient i |>.coeFn_toLp,
      continuumBoundedMultiplier_ae c C hC hc hbound (continuumH1Jet (some i) u),
      continuumBoundedMultiplier_ae (dc i) C hC (hdc i) (hderiv i) (continuumH1Jet none u),
      Lp.coeFn_add (M (continuumH1Jet (some i) u)) (D i (continuumH1Jet none u))] with x hx h1 h2 ha'
    change (continuumH1Jet (some i) (F u)) x = _ at hx
    change (M (continuumH1Jet (some i) u)) x = _ at h1
    change (D i (continuumH1Jet none u)) x = _ at h2
    change (continuumH1Jet (some i) (F u)) x = (M (continuumH1Jet (some i) u)+D i (continuumH1Jet none u)) x
    change (M (continuumH1Jet (some i) u)+D i (continuumH1Jet none u)) x = (M (continuumH1Jet (some i) u)) x+(D i (continuumH1Jet none u)) x at ha'
    exact hx.trans (by rw [ha',h1,h2])
  obtain ⟨P,hP,hPeq⟩ := continuumSobolevMap_generic continuumH1Jet
    (by exact sobolevEmbedding_injective) continuumH1_normSq M D C hC hM hD F hF0 hFi
  refine ⟨P,hP,?_,?_⟩
  · intro u
    rw [hPeq]
    change continuumH1Jet none (F u) =ᵐ[volume] _
    rw [hF0]
    exact continuumBoundedMultiplier_ae c C hC hc hbound _
  · intro u i
    have hh := (h u).memLp_gradient i |>.coeFn_toLp
    change continuumH1Jet (some i) (F u) =ᵐ[volume] _ at hh
    have he := congrArg (fun z : ContinuumH1 => continuumH1Jet (some i) z) (hPeq u)
    exact (Filter.EventuallyEq.of_eq (congrArg (fun z : ContinuumL2 => (z : R3 → ℂ)) he)).trans hh

end MolecularGround
