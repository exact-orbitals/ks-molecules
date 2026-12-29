module

public import MolecularGround.Fractional.TrimerCarrierMaximum
public import MolecularGround.Fractional.TrimerCarrierLaplacian
public import MolecularGround.Fractional.TrimerCarrierBarrierTerms

/-! The normalized exterior signed error is propagated from a finite
matching sphere with the actual inhomogeneous source. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem exterior_classical_compare {R : ℝ} {u q V : R3 → ℝ}
    (hu : ContinuousOn u {x | R ≤ ‖x‖}) (hq : ContinuousOn q {x | R ≤ ‖x‖})
    (huS : ContDiffOn ℝ ∞ u {x | R < ‖x‖}) (hqS : ContDiffOn ℝ ∞ q {x | R < ‖x‖})
    (hDec : ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → u x < ε)
    (hqP : ∀ x, R ≤ ‖x‖ → 0 ≤ q x) (hV : ∀ x, R < ‖x‖ → 0 < V x)
    (hEq : ∀ x, R < ‖x‖ → 2 * V x * (u x - q x) ≤ Δ u x - Δ q x)
    (hTrace : ∀ x, ‖x‖ = R → u x ≤ q x) :
    ∀ x, R ≤ ‖x‖ → u x ≤ q x := by
  intro x hx
  by_contra! hx'
  let δ := (u x - q x) / 2
  obtain ⟨S, hS⟩ := hDec δ (by dsimp [δ]; linarith)
  let L := max S (‖x‖ + 1)
  let K := {y : R3 | R ≤ ‖y‖} ∩ Metric.closedBall 0 L
  have hK : IsCompact K := (isCompact_closedBall (0 : R3) L).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hxK : x ∈ K := ⟨hx, mem_closedBall_zero_iff.mpr
    ((by linarith : ‖x‖ ≤ ‖x‖ + 1).trans (le_max_right _ _))⟩
  let f := fun y => u y - q y
  have hC : ContinuousOn f K := (hu.mono inter_subset_left).sub (hq.mono inter_subset_left)
  obtain ⟨y, hy, hMax⟩ := hK.exists_isMaxOn ⟨x, hxK⟩ hC
  have hyP : 0 < f y := (sub_pos.mpr hx').trans_le (hMax hxK)
  have hyR : R < ‖y‖ := by
    refine lt_of_le_of_ne hy.1 fun he => ?_
    exact hyP.not_ge (sub_nonpos.mpr (hTrace y he.symm))
  have hyL : ‖y‖ < L := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hy.2) fun he => ?_
    have hDec' := hS y (he ▸ le_max_left S (‖x‖ + 1))
    have hqy := hqP y hyR.le
    have hMax' := hMax hxK
    dsimp [f, δ] at hMax' hDec'
    linarith
  have hOpen : IsOpen ({z : R3 | R < ‖z‖} ∩ Metric.ball 0 L) :=
    (isOpen_lt continuous_const continuous_norm).inter Metric.isOpen_ball
  have hSub : {z : R3 | R < ‖z‖} ∩ Metric.ball 0 L ⊆ K :=
    fun z hz => ⟨(show R < ‖z‖ from hz.1).le, Metric.ball_subset_closedBall hz.2⟩
  have hN : K ∈ 𝓝 y :=
    mem_of_superset (hOpen.mem_nhds ⟨hyR, mem_ball_zero_iff.mpr hyL⟩) hSub
  have heN : {z : R3 | R < ‖z‖} ∈ 𝓝 y := (isOpen_lt continuous_const continuous_norm).mem_nhds hyR
  have huf : ContDiffAt ℝ 2 u y := (huS.contDiffAt heN).of_le (by simp)
  have hqf : ContDiffAt ℝ 2 q y := (hqS.contDiffAt heN).of_le (by simp)
  have hLap : Δ f y = Δ u y - Δ q y := huf.laplacian_sub hqf
  have hG := gaugeDrift_nonpos_at_localMax (w := fun _ => 1) (huf.sub hqf) (hMax.isLocalMax hN)
  have hConst (i : Fin 3) : partialDeriv i (fun _ : R3 => (1 : ℝ)) y = 0 := by
    unfold partialDeriv
    simp
  simp only [gaugeDrift, hConst, zero_div, zero_smul, Finset.sum_const_zero, smul_zero, add_zero] at hG
  have hEq' := (hEq y hyR).trans (hLap ▸ hG)
  exact (not_lt_of_ge hEq') (mul_pos (mul_pos (by norm_num) (hV y hyR)) hyP)

/-- Signed comparison against a scalar supersolution. The finite-sphere
trace is supplied for the same scalar error that occurs in its equation. -/
theorem signedExterior_trace_compare {R : ℝ} {e q V s : R3 → ℝ}
    (he : ContinuousOn e {x | R ≤ ‖x‖}) (hq : ContinuousOn q {x | R ≤ ‖x‖})
    (heS : ContDiffOn ℝ ∞ e {x | R < ‖x‖}) (hqS : ContDiffOn ℝ ∞ q {x | R < ‖x‖})
    (hDec : ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → |e x| < ε)
    (hqP : ∀ x, R ≤ ‖x‖ → 0 ≤ q x) (hV : ∀ x, R < ‖x‖ → 0 < V x)
    (hEq : ∀ x, R < ‖x‖ → |Δ e x - 2 * V x * e x| ≤ 2 * s x)
    (hSuper : ∀ x, R < ‖x‖ → Δ q x ≤ 2 * (V x * q x - s x))
    (hTrace : ∀ x, ‖x‖ = R → |e x| ≤ q x) :
    ∀ x, R ≤ ‖x‖ → |e x| ≤ q x := by
  have decay (u : R3 → ℝ) (hu : ∀ x, u x ≤ |e x|) :
      ∀ ε > 0, ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → u x < ε := by
    intro ε hε
    obtain ⟨S, hS⟩ := hDec ε hε
    exact ⟨S, fun x hx => (hu x).trans_lt (hS x hx)⟩
  have hPlus := exterior_classical_compare he hq heS hqS (decay e (fun _ => le_abs_self _)) hqP hV
    (fun x hx => by linarith [(abs_le.mp (hEq x hx)).1, hSuper x hx])
    (fun x hx => (le_abs_self _).trans (hTrace x hx))
  have hMinus := exterior_classical_compare he.neg hq heS.neg hqS (decay (-e) (fun _ => neg_le_abs _))
    hqP hV (fun x hx => by
      have he2 : ContDiffAt ℝ 2 e x :=
        (heS.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)).of_le (by simp)
      have h : Δ (-e) x = - Δ e x := by
        rw [← neg_one_smul ℝ e, InnerProductSpace.laplacian_smul (-1 : ℝ) he2, neg_one_smul]
      rw [h]
      change 2 * V x * (-e x - q x) ≤ _
      linarith [(abs_le.mp (hEq x hx)).2, hSuper x hx])
    (fun x hx => (neg_le_abs _).trans (hTrace x hx))
  exact fun x hx => abs_le.mpr ⟨neg_le.mp (hMinus x hx), hPlus x hx⟩

/-- Transfer a finite-sphere same-ion comparison to the common exterior
gauge. The scaled source error is derived from the signed difference
equation and the local ratio of the multicenter weight to the radial one. -/
theorem physicalSigned_trace_to_gauge {D κ I R C A ε M : ℝ}
    (hD : 0 < D) (hκ : 0 < κ) (hI : κ ^ 2 / 2 = I) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (_hε : 0 ≤ ε) (_hM : 0 ≤ M)
    {b b₀ S q : R3 → ℝ}
    (hb : ContinuousOn b {x | R ≤ ‖x‖}) (hb₀ : ContinuousOn b₀ {x | R ≤ ‖x‖})
    (hbS : ContDiffOn ℝ ∞ b {x | R < ‖x‖}) (hb₀S : ContDiffOn ℝ ∞ b₀ {x | R < ‖x‖})
    (hDecay : ∀ δ > 0, ∃ L : ℝ, ∀ x, L ≤ ‖x‖ → |b x - b₀ x| < δ)
    (hV : ∀ x : R3, R < ‖x‖ → 0 < I - 1 / ‖x‖)
    (hSource : ∀ x, R < ‖x‖ →
      |(Δ b x - 2 * (I - 1 / ‖x‖) * b x) -
        (Δ b₀ x - 2 * (I - 1 / ‖x‖) * b₀ x)| ≤ 2 * (C * D * S x / ‖x‖ ^ 2))
    (hq : ContinuousOn q {x | R ≤ ‖x‖}) (hqS : ContDiffOn ℝ ∞ q {x | R < ‖x‖})
    (hqP : ∀ x, R ≤ ‖x‖ → 0 ≤ q x)
    (hSuper : ∀ x, R < ‖x‖ → Δ q x ≤ 2 * ((I - 1 / ‖x‖) * q x - C * D * S x / ‖x‖ ^ 2))
    (hTrace : ∀ x, ‖x‖ = R → |b x - b₀ x| ≤ ε * S x)
    (hTraceQ : ∀ x, ‖x‖ = R → ε * S x ≤ q x)
    {Ω : Set R3} (hΩ : IsOpen Ω) (hΩR : Ω ⊆ {x | R < ‖x‖})
    (hCap : let w := fun x : R3 => carrierWeight κ (κ⁻¹ - 1) ‖x‖
      ∀ x ∈ Ω, q x / w x ≤ ε * M ∧ S x / w x ≤ A) :
    let p := κ⁻¹ - 1
    let w := fun x : R3 => carrierWeight κ p ‖x‖
    let error := fun x => (b x - b₀ x) / w x
    (∀ x ∈ Ω, |error x| ≤ ε * M) ∧
    ∀ x ∈ Ω, |scaledCarrierGauge D κ p error x| ≤
      2 * C * A / D + |p * (p + 1)| * (ε * M) / D ^ 2 := by
  let e := fun x => b x - b₀ x
  let p := κ⁻¹ - 1
  let w := fun x : R3 => carrierWeight κ p ‖x‖
  let error := fun x => e x / w x
  have heS := hbS.sub hb₀S
  have hΔ (x : R3) (hx : R < ‖x‖) : Δ e x = Δ b x - Δ b₀ x := by
    have hn : {y : R3 | R < ‖y‖} ∈ 𝓝 x := (isOpen_lt continuous_const continuous_norm).mem_nhds hx
    exact ((hbS.contDiffAt hn).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).laplacian_sub
      ((hb₀S.contDiffAt hn).of_le (by simp))
  have hRes (x : R3) (hx : R < ‖x‖) :
      |Δ e x - 2 * (I - 1 / ‖x‖) * e x| ≤ 2 * (C * D * S x / ‖x‖ ^ 2) := by
    rw [hΔ x hx]
    convert hSource x hx using 2
    dsimp [e]
    ring
  have hErr := signedExterior_trace_compare (hb.sub hb₀) hq heS hqS hDecay hqP hV hRes hSuper
    (fun x hx => (hTrace x hx).trans (hTraceQ x hx))
  have hwP (x : R3) : 0 < w x := Real.exp_pos _
  have hAmp (x : R3) (hx : x ∈ Ω) : |error x| ≤ ε * M := by
    change |e x / w x| ≤ _
    rw [abs_div, abs_of_pos (hwP x)]
    exact (div_le_div_of_nonneg_right (hErr x (hΩR hx).le) (hwP x).le).trans (hCap x hx).1
  refine ⟨hAmp, fun x hx => ?_⟩
  have hxR := hΩR hx
  have hr : 0 < ‖x‖ := hR.trans_lt hxR
  let s := (Δ e x - 2 * (I - 1 / ‖x‖) * e x) / 2
  have hS : |s| ≤ C * D * S x / ‖x‖ ^ 2 := by
    dsimp [s]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    linarith [hRes x hxR]
  have hEq : Δ e x = 2 * ((I - 1 / ‖x‖) * e x + s) := by dsimp [s]; ring
  have hG := carrierWeight_signedEquation hΩ hx
    (fun x hx => norm_ne_zero_iff.mp (hR.trans_lt (hΩR hx)).ne') hκ hI (heS.mono hΩR) hEq
  change gaugeDrift w error x = 2 * s / w x - (p * (p + 1) / ‖x‖ ^ 2) * error x at hG
  change |(‖x‖ ^ 2 / D ^ 2) * gaugeDrift w error x| ≤ _
  rw [hG, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2 / D ^ 2)]
  have hS' : |2 * s / w x| ≤ (2 * C * D * A) / ‖x‖ ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (hwP x).le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * (C * D * S x / ‖x‖ ^ 2)) / w x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by norm_num)) (hwP x).le
      _ = (2 * C * D / ‖x‖ ^ 2) * (S x / w x) := by ring
      _ ≤ (2 * C * D / ‖x‖ ^ 2) * A := mul_le_mul_of_nonneg_left (hCap x hx).2 (by positivity)
      _ = _ := by ring
  have hP' : |(p * (p + 1) / ‖x‖ ^ 2) * error x| ≤
      (|p * (p + 1)| / ‖x‖ ^ 2) * (ε * M) := by
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
    exact mul_le_mul_of_nonneg_left (hAmp x hx) (by positivity)
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hS' hP')) (by positivity)).trans_eq ?_
  change (‖x‖ ^ 2 / D ^ 2) * (2 * C * D * A / ‖x‖ ^ 2 +
    |p * (p + 1)| / ‖x‖ ^ 2 * (ε * M)) =
      2 * C * A / D + |p * (p + 1)| * (ε * M) / D ^ 2
  field_simp [hD.ne', hr.ne']

end MolecularGround.Fractional.ReciprocalCrossing
