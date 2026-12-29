module

public import MolecularGround.Analysis.SmoothDensity
public import MolecularGround.Analysis.ConePairing

/-! Common-field regularity is preserved by lifting a spectator wave against
a smooth compact function of the tagged coordinate. -/

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Division

variable {n m q : ℕ} (e : Division n m q)

private lemma tensor_memLp {w : Config m → ℝ} {u : Config q → ℂ}
    (hw : MemLp w 2 volume) (hu : MemLp u 2 volume) :
    MemLp (fun x => w (e.leaving x) • u (e.staying x)) 2 volume := by
  obtain ⟨-, he⟩ := e.eLpNorm_tensor hw.aestronglyMeasurable hu.aestronglyMeasurable
  rw [memLp_iff, he]
  exact ENNReal.mul_lt_top hw.eLpNorm_lt_top hu.eLpNorm_lt_top

private lemma tensor_limit {w : Config m → ℝ} (hw : MemLp w 2 volume)
    {u : ℕ → Config q → ℂ} {f : Config q → ℂ} (h : L2Limit univ u f) :
    L2Limit univ (fun k x => w (e.leaving x) • u k (e.staying x))
      (fun x => w (e.leaving x) • f (e.staying x)) := by
  refine ⟨fun k => e.tensor_memLp hw (h.memLp k), e.tensor_memLp hw h.memLp_limit,
    ?_, by simp, by simp⟩
  have he (k : ℕ) :
      eLpNorm ((fun x => w (e.leaving x) • u k (e.staying x)) -
        fun x => w (e.leaving x) • f (e.staying x)) 2 volume =
        eLpNorm w 2 volume * eLpNorm (u k - f) 2 volume := by
    change eLpNorm (fun x => w (e.leaving x) • u k (e.staying x) -
      w (e.leaving x) • f (e.staying x)) 2 volume = _
    simpa only [Pi.sub_apply, smul_sub] using
      (e.eLpNorm_tensor hw.aestronglyMeasurable
        ((h.memLp k).sub h.memLp_limit).aestronglyMeasurable).2
  simp_rw [he]
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul h.tendsto (Or.inr (ne_of_lt hw.eLpNorm_lt_top))

private def tensorGradient (w : Config m → ℝ) (u : Config q → ℂ)
    (g : Fin q × Fin 3 → Config q → ℂ) (p : Fin n × Fin 3) (x : Config n) : ℂ :=
  match e.symm p.1 with
  | .inl j => partialDeriv (j,p.2) w (e.leaving x) • u (e.staying x)
  | .inr j => w (e.leaving x) • g (j,p.2) (e.staying x)

private lemma tensorGradient_inl (w : Config m → ℝ) (u : Config q → ℂ)
    (g : Fin q × Fin 3 → Config q → ℂ) (p : Fin m × Fin 3) (x : Config n) :
    e.tensorGradient w u g (e (.inl p.1),p.2) x =
      partialDeriv p w (e.leaving x) • u (e.staying x) := by
  simp [tensorGradient]

private lemma tensorGradient_inr (w : Config m → ℝ) (u : Config q → ℂ)
    (g : Fin q × Fin 3 → Config q → ℂ) (p : Fin q × Fin 3) (x : Config n) :
    e.tensorGradient w u g (e (.inr p.1),p.2) x =
      w (e.leaving x) • g p (e.staying x) := by
  simp [tensorGradient]

private lemma tensor_gradient {w : Config m → ℝ} {u : Config q → ℂ}
    {g : Fin q × Fin 3 → Config q → ℂ} (hw : IsTest w) (hu : HasH1Gradient u g) :
    HasH1Gradient (fun x => w (e.leaving x) • u (e.staying x)) (e.tensorGradient w u g) := by
  obtain ⟨v,hvs,hv,hvg,-⟩ := hu.exists_smoothing
  have h1 (k : ℕ) : HasH1Gradient (fun x => w (e.leaving x) • v k (e.staying x))
      (e.tensorGradient w (v k) fun p => partialDeriv p (v k)) := by
    have hdw : ContDiff ℝ ∞ (fun x => w (e.leaving x)) := hw.smooth.comp e.leavingL.contDiff
    have hdv : ContDiff ℝ ∞ (fun x => v k (e.staying x)) := (hvs k).comp e.stayingL.contDiff
    have hder (p : Fin n × Fin 3) (x : Config n) :
        partialDeriv p (fun x => w (e.leaving x) • v k (e.staying x)) x =
          e.tensorGradient w (v k) (fun p => partialDeriv p (v k)) p x := by
      rw [partialDeriv_smul (hdw.differentiable (by simp) x) (hdv.differentiable (by simp) x)]
      have hright : partialDeriv p (fun z => v k (e.staying z)) x =
          fderiv ℝ (v k) (e.staying x) (e.staying (EuclideanSpace.single p 1)) := by
        have h := ((hvs k).differentiable (by simp) (e.staying x)).hasFDerivAt.comp x
          e.stayingL.hasFDerivAt
        exact congrArg (fun A : Config n →L[ℝ] ℂ => A (EuclideanSpace.single p 1)) h.fderiv
      rw [hright]
      rcases p with ⟨i,c⟩
      rcases e.surjective i with ⟨a,rfl⟩
      cases a with
      | inl j =>
        rw [e.partialDeriv_leaving_inl hw.smooth (j,c), e.staying_single_inl (j,c), map_zero,
          smul_zero, zero_add, e.tensorGradient_inl _ _ _ (j,c)]
      | inr j =>
        rw [e.partialDeriv_leaving_inr hw.smooth (j,c), e.staying_single_inr (j,c), zero_smul,
          add_zero, e.tensorGradient_inr _ _ _ (j,c)]
        rfl
    have hG (p : Fin n × Fin 3) :
        MemLp (e.tensorGradient w (v k) (fun p => partialDeriv p (v k)) p) 2 volume := by
      rcases p with ⟨i,c⟩
      rcases e.surjective i with ⟨a,rfl⟩
      cases a with
      | inl j =>
        simpa only [funext (e.tensorGradient_inl _ _ _ (j,c))] using
          e.tensor_memLp (hw.partialDeriv (j,c)).memLp (hv.memLp k)
      | inr j =>
        simpa only [funext (e.tensorGradient_inr _ _ _ (j,c))] using
          e.tensor_memLp hw.memLp ((hvg (j,c)).memLp k)
    refine ⟨e.tensor_memLp hw.memLp (hv.memLp k),hG,fun η hη p => ?_⟩
    have hsm : ContDiff ℝ ∞ (fun x => w (e.leaving x) • v k (e.staying x)) := hdw.smul hdv
    simpa only [hder] using (hasWeakGradient_of_contDiff hsm) η hη p
  refine HasH1Gradient.of_limit h1 (e.tensor_limit hw.memLp hv.mono_univ) fun p => ?_
  rcases p with ⟨i,c⟩
  rcases e.surjective i with ⟨a,rfl⟩
  cases a with
  | inl j =>
    simpa only [funext (e.tensorGradient_inl _ _ _ (j,c))] using
      e.tensor_limit (hw.partialDeriv (j,c)).memLp hv.mono_univ
  | inr j =>
    simpa only [funext (e.tensorGradient_inr _ _ _ (j,c))] using
      e.tensor_limit hw.memLp (hvg (j,c)).mono_univ

private lemma staying_ae (P : Config q → Prop) (h : ∀ᵐ y ∂volume, P y) :
    ∀ᵐ x ∂volume, P (e.staying x) := by
  let E := ((WithLp.prodContinuousLinearEquiv 2 ℝ (Config m) (Config q)).symm.toHomeomorph.trans
    e.joinL.toHomeomorph).toMeasurableEquiv
  have hm : MeasurePreserving E volume volume := e.measurePreserving_join
  have hs : QuasiMeasurePreserving (@Prod.snd (Config m) (Config q)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd
  have hp := ((hs.comp (MeasurePreserving.symm E hm).quasiMeasurePreserving).ae h)
  filter_upwards [hp] with x hx
  change P (e.staying x) at hx
  exact hx

private lemma isTest_alongField {ξ : R3 → ℝ} (hξ : IsTest ξ) {w : Config m → ℝ}
    (hw : IsTest w) (c : Fin 3) : IsTest (alongField ξ c w) :=
  isTest_finsetSum _ fun j _ => (hw.partialDeriv (j,c)).pos_mul hξ.smooth j

private lemma tensor_isSobolevOne {w : Config m → ℝ} (hw : IsTest w)
    {u : Config q → ℂ} (hu : IsSobolev 1 u) :
    IsSobolev 1 (fun x => w (e.leaving x) • u (e.staying x)) := by
  obtain ⟨g,hg,-⟩ := hu
  have h := e.tensor_gradient hw hg
  exact ⟨_,h,h.memLp_gradient⟩

private lemma tensor_hasField {ξ : R3 → ℝ} (hξ : IsTest ξ) {w : Config m → ℝ}
    (hw : IsTest w) {u v : Config q → ℂ} {c : Fin 3}
    (hu : IsSobolev 1 u) (hv : HasField ξ c u v) :
    HasField ξ c (fun x => w (e.leaving x) • u (e.staying x))
      (fun x => alongField ξ c w (e.leaving x) • u (e.staying x) +
        w (e.leaving x) • v (e.staying x)) := by
  obtain ⟨g,hg,-⟩ := hu
  have hfield := (e.tensor_gradient hw hg).hasField hξ c
  have hv' := e.staying_ae _ ((hg.hasField hξ c).ae_eq hv)
  have he :
      (fun x => ∑ j, ξ (pos x j) • e.tensorGradient w u g (j,c) x) =ᵐ[volume]
      (fun x => alongField ξ c w (e.leaving x) • u (e.staying x) +
        w (e.leaving x) • v (e.staying x)) := by
    filter_upwards [hv'] with x hx
    rw [← hx, ← Equiv.sum_comp e, Fintype.sum_sum_type, alongField]
    congr 1
    · rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e.tensorGradient_inl _ _ _ (j,c), e.pos_leaving, smul_smul]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e.tensorGradient_inr _ _ _ (j,c), e.pos_staying, smul_smul, smul_smul, mul_comm]
  refine ⟨hfield.memLp,hfield.memLp_field.ae_eq he,fun η hη => ?_⟩
  rw [hfield.weak η hη]
  congr 1
  exact integral_congr_ae (he.mono fun x hx => congrArg (η x • ·) hx)

/-- A test function in the lifted coordinates preserves arbitrary common-field
order of the spectator wave, with one Euclidean weak derivative in L². -/
theorem isFieldRegular_tensor {ξ : R3 → ℝ} (hξ : IsTest ξ) :
    ∀ {k : ℕ} {w : Config m → ℝ}, IsTest w → ∀ {u : Config q → ℂ},
      IsFieldRegular ξ 1 k u →
      IsFieldRegular ξ 1 k (fun x => w (e.leaving x) • u (e.staying x)) := by
  intro k
  induction k with
  | zero =>
    intro w hw u hu
    exact e.tensor_isSobolevOne hw hu
  | succ k ih =>
    intro w hw u hu
    refine ⟨e.tensor_isSobolevOne hw hu.1,fun c => ?_⟩
    obtain ⟨v,hv,hvr⟩ := hu.2 c
    exact ⟨_,e.tensor_hasField hξ hw hu.1 hv,
      (ih (isTest_alongField hξ hw c) hu.of_succ).add hξ (ih hw hvr)⟩

end MolecularGround.Division
