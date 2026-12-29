module

public import MolecularGround.Fractional.TrimerOneBodyMirror
public import MolecularGround.Recenter
public import MolecularGround.Analysis.Rotation
import all MolecularGround.Fractional.TrimerOneBodyMirror

/-! Covariance of the closed form and representing matrices under rigid placement. -/

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.RigidPlacement

def map (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3) : R3 ≃ᵢ R3 :=
  (L.toIsometryEquiv).trans (IsometryEquiv.addRight p)

@[simp] theorem map_apply (L : R3 ≃ₗᵢ[ℝ] R3) (p x : R3) : map L p x = p + L x := by
  change L x + p = _
  exact add_comm _ _

theorem map_measurePreserving (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3) :
    MeasurePreserving (map L p) volume volume := by
  have hm : ⇑(map L p) = fun x => L x + p := funext fun x => (map_apply L p x).trans (add_comm _ _)
  rw [hm]
  exact (measurePreserving_add_right volume p).comp L.measurePreserving

theorem map_inverse (L : R3 ≃ₗᵢ[ℝ] R3) (p x : R3) :
    map L.symm (-(L.symm p)) (map L p x) = x := by
  simp

private theorem isTest_comp (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3)
    {f : R3 → ℂ} (h : IsTest f) : IsTest (f ∘ map L p) := by
  refine ⟨h.smooth.comp ?_, h.compact.comp_homeomorph (map L p).toHomeomorph⟩
  have hm : ⇑(map L p) = fun x => p + L x := funext (map_apply L p)
  rw [hm]
  exact contDiff_const.add L.contDiff

theorem potentialForm_comp (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3)
    (v : R3 → ℝ) {f : R3 → ℂ} (h : IsTest f) :
    potentialForm (v ∘ map L p) (f ∘ map L p) = potentialForm v f := by
  have hgrad i x : partialDeriv i (f ∘ map L p) x =
      ∑ j, L (EuclideanSpace.single i 1) j • partialDeriv j f (map L p x) := by
    have hL : HasFDerivAt (map L p) (L : R3 →L[ℝ] R3) x := by
      have hm : ⇑(map L p) = fun y => L y + p := funext fun y => (map_apply L p y).trans (add_comm _ _)
      rw [hm]
      exact (L : R3 →L[ℝ] R3).hasFDerivAt.add_const p
    have hd := ((h.smooth.differentiable (by simp) (map L p x)).hasFDerivAt.comp x hL).fderiv
    rw [partialDeriv, hd, ContinuousLinearMap.comp_apply]
    exact fderiv_apply_eq_sum f (map L p x) (L (EuclideanSpace.single i 1))
  have he (x : R3) : ∑ i, ‖partialDeriv i (f ∘ map L p) x‖ ^ 2 =
      ∑ i, ‖partialDeriv i f (map L p x)‖ ^ 2 := by
    simp_rw [hgrad]
    exact EquilateralTrimer.mirror_rotate_sq L _
  unfold potentialForm
  simp_rw [he, Function.comp_apply]
  have mp := map_measurePreserving L p
  have emb := (map L p).toHomeomorph.measurableEmbedding
  rw [mp.integral_comp emb (fun x => ∑ i, ‖partialDeriv i f x‖ ^ 2),
    mp.integral_comp emb (fun x => v x * ‖f x‖ ^ 2)]

private theorem norm_comp (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3) (f : R3 → ℂ) :
    eLpNorm (f ∘ map L p) 2 volume = eLpNorm f 2 volume := by
  by_cases hf : AEStronglyMeasurable f volume
  · exact eLpNorm_comp_measurePreserving hf (map_measurePreserving L p)
  · have hf' : ¬ AEStronglyMeasurable (f ∘ map L p) volume :=
      mt ((map_measurePreserving L p).aestronglyMeasurable_comp_iff
        (map L p).toHomeomorph.measurableEmbedding).mp hf
    simp [eLpNorm, hf, hf']

theorem closedForm_comp (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3)
    {v : R3 → ℝ} {f : R3 → ℂ} {E : ℝ} (h : HasClosedFormValue v f E) :
    HasClosedFormValue (v ∘ map L p) (f ∘ map L p) E := by
  obtain ⟨u,hu,hL,hE⟩ := h
  refine ⟨fun k => u k ∘ map L p,⟨fun k => isTest_comp L p (hu.1 k),?_⟩,?_,?_⟩
  · exact hu.2.congr fun q => (potentialForm_comp L p v (isTest_sub (hu.1 q.1) (hu.1 q.2))).symm
  · exact hL.congr fun k => (norm_comp L p (u k-f)).symm
  · exact hE.congr fun k => (potentialForm_comp L p v (hu.1 k)).symm

def matrix (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3) {N : ℝ} (γ : DensityMatrix ℂ N) :
    DensityMatrix ℂ N where
  orbital i := γ.orbital i ∘ map L p
  occupation := γ.occupation
  memLp i hi := (γ.memLp i hi).comp_measurePreserving (map_measurePreserving L p)
  orthonormal i j hi hj := by
    simp only [Function.comp_apply]
    rw [(map_measurePreserving L p).integral_comp (map L p).toHomeomorph.measurableEmbedding
      (fun x => inner ℂ (γ.orbital i x) (γ.orbital j x))]
    exact γ.orthonormal i j hi hj
  occupation_nonneg := γ.occupation_nonneg
  occupation_le_two := γ.occupation_le_two
  trace := γ.trace

theorem matrix_energy (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3) {N E : ℝ}
    {γ : DensityMatrix ℂ N} {v : R3 → ℝ} (h : γ.HasEnergy v E) :
    (matrix L p γ).HasEnergy (v ∘ map L p) E := by
  obtain ⟨e,he,hs⟩ := h
  exact ⟨e,fun i hi => closedForm_comp L p (he i hi),hs⟩

theorem represents_comp (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3) {N : ℝ}
    {v ρ σ : R3 → ℝ} (h : Represents N v ρ)
    (hρ : (ρ ∘ map L p) =ᵐ[volume] σ) : Represents N (v ∘ map L p) σ := by
  obtain ⟨γ,⟨E,hE,hMin⟩,hγρ⟩ := h
  refine ⟨matrix L p γ,⟨E,matrix_energy L p hE,?_⟩,?_⟩
  · intro Y E' hY
    have hRev := matrix_energy L.symm (-(L.symm p)) hY
    have he : (v ∘ map L p) ∘ map L.symm (-(L.symm p)) = v := by
      funext x
      simp [Function.comp_apply]
    exact hMin _ E' (he ▸ hRev)
  · filter_upwards [(map_measurePreserving L p).quasiMeasurePreserving.ae hγρ,hρ] with x hx hy
    exact hy ▸ hx

theorem inInfinitesimalClass_comp (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3)
    {v : R3 → ℝ} (h : InInfinitesimalClass v) :
    InInfinitesimalClass (v ∘ map L p) := by
  refine ⟨h.1.comp_measurePreserving (map_measurePreserving L p),fun ε hε => ?_⟩
  obtain ⟨C,hC⟩ := h.2 ε hε
  refine ⟨C,fun f g hg => ?_⟩
  let T := map L.symm (-(L.symm p))
  let G : Fin 3 → R3 → ℂ := fun i x =>
    ∑ j, L.symm (EuclideanSpace.single i 1) j • g j (T x)
  have hg' : HasH1Gradient (f ∘ T) G := by
    have hm : ⇑T = fun x => L.symm x + (-(L.symm p)) :=
      funext fun x => (map_apply L.symm _ x).trans (add_comm _ _)
    simp only [G,hm]
    exact (hg.translate (-(L.symm p))).comp_isometry L.symm
  obtain ⟨hi,hb⟩ := hC (f ∘ T) G hg'
  have mp := map_measurePreserving L p
  have emb := (map L p).toHomeomorph.measurableEmbedding
  have hcomp (x : R3) : T (map L p x) = x := map_inverse L p x
  have he (x : R3) : (∑ i, ‖G i (map L p x)‖ ^ 2) =
      ∑ i, ‖g i x‖ ^ 2 := by
    simp only [G,hcomp]
    exact EquilateralTrimer.mirror_rotate_sq L.symm _
  refine ⟨?_,?_⟩
  · have hint := mp.integrable_comp_of_integrable hi
    change Integrable (fun x => |v (map L p x)| * ‖f (T (map L p x))‖ ^ 2) at hint
    simpa only [Function.comp_apply,hcomp] using hint
  · rw [← mp.integral_comp emb (fun x => |v x| * ‖(f ∘ T) x‖ ^ 2),
      ← mp.integral_comp emb (fun x => ∑ i, ‖G i x‖ ^ 2),
      ← mp.integral_comp emb (fun x => ‖(f ∘ T) x‖ ^ 2)] at hb
    simpa only [Function.comp_apply,hcomp,he] using hb

theorem pullback {N : ℝ} {ρ r v : R3 → ℝ} (L : R3 ≃ₗᵢ[ℝ] R3) (p : R3)
    (hρ : (fun x => ρ (p + L x)) =ᵐ[volume] r) (h : Represents N v ρ)
    (hv : InInfinitesimalClass v) : ∃ w, Represents N w r ∧ InInfinitesimalClass w :=
  ⟨v ∘ map L p,represents_comp L p h (by
    change (fun x => ρ (map L p x)) =ᵐ[volume] r
    simpa only [map_apply] using hρ),
    inInfinitesimalClass_comp L p hv⟩

end MolecularGround.Fractional.RigidPlacement
