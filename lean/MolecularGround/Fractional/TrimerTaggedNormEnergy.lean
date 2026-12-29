module

public import MolecularGround.Fractional.TrimerTaggedKatoWeak
public import MolecularGround.Analysis.LocalElliptic

/-! The full tagged Hilbert vector retains its derivative energy in the
distributional identities for its squared norm. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem integral_weight_inner_limit {a : R3 → ℝ} (ha : IsTest a)
    {u v : ℕ → R3 → H} {f g : R3 → H}
    (hu : L2Limit univ u f) (hv : L2Limit univ v g) :
    Tendsto (fun k => ∫ x, a x * ⟪u k x,v k x⟫_ℝ) atTop
      (𝓝 (∫ x, a x * ⟪f x,g x⟫_ℝ)) := by
  obtain ⟨C,hC⟩ := ha.isBoundedSmooth_of_compact.bounded
  have h := hu.smul_tendsto (a := fun _ => a) (b := a)
    (fun _ => ha.smooth.continuous.aestronglyMeasurable) (C := C) (fun _ => hC)
    (.of_forall fun _ => tendsto_const_nhds)
  simpa only [real_inner_smul_left] using h.integral_inner hv

omit [CompleteSpace H] in
private theorem integral_weight_inner_integrable {a : R3 → ℝ} (ha : IsTest a)
    {f g : R3 → H} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable fun x => a x * ⟪f x,g x⟫_ℝ := by
  simpa only [real_inner_smul_left] using
    integrable_inner_of_memLp (ha.isBoundedSmooth_of_compact.memLp hf) hg

omit [CompleteSpace H] in
private theorem taggedNorm_sq_partial_smooth {u : R3 → H} (hu : ContDiff ℝ ∞ u) (i : Fin 3) (x : R3) :
    partialDeriv i (fun y => ‖u y‖ ^ 2) x = 2 * ⟪u x, partialDeriv i u x⟫_ℝ := by
  have hd := hu.differentiable (by simp) x
  simp only [← real_inner_self_eq_norm_sq, partialDeriv, fderiv_inner_apply ℝ hd hd,
    real_inner_comm (fderiv ℝ u x (EuclideanSpace.single i 1)) (u x), two_mul]

theorem taggedNorm_sq_weak_gradient {u l : R3 → H} {G : Fin 3 → R3 → H}
    (hu : HasH2Laplacian u G l) {η : R3 → ℝ} (hη : IsTest η) (i : Fin 3) :
    (∫ x, partialDeriv i η x * ‖u x‖ ^ 2) = -(2 * ∫ x, η x * ⟪u x,G i x⟫_ℝ) := by
  obtain ⟨v,M,hv,_⟩ := hu.exists_testLimit
  have hL := integral_weight_inner_limit (hη.partialDeriv i) hv.limit hv.limit
  have hR := ((integral_weight_inner_limit hη hv.limit (hv.gradient i)).const_mul 2).neg
  simp only [real_inner_self_eq_norm_sq] at hL
  have hPair (k : ℕ) :
      (∫ x, partialDeriv i η x * ‖v k x‖ ^ 2) =
        -(2 * ∫ x, η x * ⟪v k x,partialDeriv i (v k) x⟫_ℝ) := by
    have hs : ContDiff ℝ ∞ (fun x : R3 => ‖v k x‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (hv.isTest k).smooth
    have h := hasWeakGradientOn_of_contDiffOn isOpen_univ hs.contDiffOn η hη (subset_univ _) i
    simp only [smul_eq_mul, taggedNorm_sq_partial_smooth (hv.isTest k).smooth] at h
    simpa only [mul_left_comm _ (2 : ℝ),integral_const_mul] using h
  exact tendsto_nhds_unique hL (by simpa only [← hPair] using hR)

theorem taggedNorm_sq_weak_laplacian {u l : R3 → H} {G : Fin 3 → R3 → H}
    (hu : HasH2Laplacian u G l) {η : R3 → ℝ} (hη : IsTest η) :
    (∫ x, Δ η x * ‖u x‖ ^ 2) =
      2 * (∫ x, η x * ⟪u x,l x⟫_ℝ) + 2 * ∑ i, ∫ x, η x * ‖G i x‖ ^ 2 := by
  obtain ⟨v,M,hv,he⟩ := hu.exists_testLimit
  have hLap := hv.laplacian.congr_ae (fun _ => ae_eq_rfl) he
  have hL := integral_weight_inner_limit hη.laplacian hv.limit hv.limit
  have hR := (integral_weight_inner_limit hη hv.limit hLap).const_mul 2
  have hG := (tendsto_finsetSum Finset.univ fun i _ =>
    integral_weight_inner_limit hη (hv.gradient i) (hv.gradient i)).const_mul 2
  simp only [real_inner_self_eq_norm_sq] at hL hG
  have hPair (k : ℕ) :
      (∫ x, Δ η x * ‖v k x‖ ^ 2) =
        2 * (∫ x, η x * ⟪v k x, Δ (v k) x⟫_ℝ) +
          2 * ∑ i, ∫ x, η x * ‖partialDeriv i (v k) x‖ ^ 2 := by
    have hV := hv.isTest k
    have hs : ContDiff ℝ ∞ (fun x : R3 => ‖v k x‖ ^ 2) := (contDiff_norm_sq ℝ).comp hV.smooth
    rw [(real_laplacian_pair_on isOpen_univ hs.contDiffOn hη (subset_univ _)).2]
    have hI := integral_weight_inner_integrable hη hV.memLp hV.laplacian.memLp
    have hG (i : Fin 3) : Integrable (fun x => η x * ‖partialDeriv i (v k) x‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using
        integral_weight_inner_integrable hη (hV.partialDeriv i).memLp (hV.partialDeriv i).memLp
    have hEq (x : R3) :
        Δ (fun y => ‖v k y‖ ^ 2) x * η x =
          2 * (η x * ⟪v k x,Δ (v k) x⟫_ℝ) + 2 * ∑ i, η x * ‖partialDeriv i (v k) x‖ ^ 2 := by
      rw [taggedNorm_sq_laplacian hV.smooth,← Finset.mul_sum]
      ring
    simp_rw [hEq]
    rw [integral_add (hI.const_mul _) ((integrable_finsetSum _ fun i _ => hG i).const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ (fun i _ => hG i)]
  exact tendsto_nhds_unique hL (by simpa only [← hPair] using hR.add hG)

/-- If a scalar representative of the squared norm is smooth on the
exterior patch, its classical derivatives equal the full tagged weak
derivative expressions almost everywhere there. -/
theorem taggedNorm_sq_derivatives_ae {u l : R3 → H} {G : Fin 3 → R3 → H}
    (hu : HasH2Laplacian u G l) {Ω : Set R3} (hΩ : IsOpen Ω) {ρ : R3 → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hEq : ρ =ᵐ[volume] fun x => ‖u x‖ ^ 2) :
    ∀ᵐ x ∂volume, x ∈ Ω →
      (∀ i, partialDeriv i ρ x = 2 * ⟪u x,G i x⟫_ℝ) ∧
        Δ ρ x = 2 * ⟪u x,l x⟫_ℝ + 2 * ∑ i, ‖G i x‖ ^ 2 := by
  have hUi := hu.hasH1Gradient.memLp
  have hGi := hu.hasH1Gradient.memLp_gradient
  let d : Fin 3 → R3 → ℝ := fun i x => 2 * ⟪u x,G i x⟫_ℝ
  have hdI (i : Fin 3) : Integrable (d i) :=
    (integrable_inner_of_memLp hUi (hGi i)).const_mul _
  have hd : HasWeakGradientOn Ω ρ d := by
    intro η hη hηΩ i
    simp only [smul_eq_mul, d]
    rw [integral_congr_ae (hEq.mono fun x hx => congrArg (partialDeriv i η x * ·) hx),
      taggedNorm_sq_weak_gradient hu hη i]
    simp_rw [mul_left_comm (η _) (2 : ℝ),integral_const_mul]
  have hD : ∀ᵐ x ∂volume, ∀ i : Fin 3, x ∈ Ω → d i x = partialDeriv i ρ x :=
    Filter.eventually_all.2 fun i => hd.ae_eq_partialDeriv hΩ
      (fun j => .of_memLp (memLp_one_iff_integrable.2 (hdI j))) hρ i
  let L : R3 → ℝ := fun x => 2 * ⟪u x,l x⟫_ℝ + 2 * ∑ i, ‖G i x‖ ^ 2
  have hηI {η : R3 → ℝ} (hη : IsTest η) (i : Fin 3) :
      Integrable (fun x => η x * ‖G i x‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using integral_weight_inner_integrable hη (hGi i) (hGi i)
  have hL : IsWeakLaplacian ρ L := by
    constructor
    · exact ((integrable_inner_of_memLp hUi hu.memLp_laplacian).const_mul _ |>.add
        ((integrable_finsetSum _ fun i _ => (hGi i).integrable_norm_pow two_ne_zero).const_mul _)).locallyIntegrable
    · intro η hη
      have hW := taggedNorm_sq_weak_laplacian hu hη
      have hReplace : (∫ x, ρ x * Δ η x) = ∫ x, Δ η x * ‖u x‖ ^ 2 :=
        integral_congr_ae (hEq.mono fun x hx => by
          change ρ x * Δ η x = Δ η x * ‖u x‖ ^ 2
          rw [hx,mul_comm])
      rw [hReplace,hW]
      have he (x : R3) : L x * η x = 2 * (η x * ⟪u x,l x⟫_ℝ) +
          2 * ∑ i, η x * ‖G i x‖ ^ 2 := by
        rw [← Finset.mul_sum]
        dsimp [L]
        ring
      simp_rw [he]
      rw [integral_add ((integral_weight_inner_integrable hη hUi hu.memLp_laplacian).const_mul _)
        ((integrable_finsetSum _ fun i _ => hηI hη i).const_mul _),
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hηI hη i]
  filter_upwards [hD,hL.ae_eq_sum_partialDeriv hΩ hρ] with x hdx hlx hx
  exact ⟨fun i => (hdx i hx).symm, (real_laplacian_sum_on hΩ hρ hx).trans (hlx hx).symm⟩

end MolecularGround.Fractional.ReciprocalCrossing
