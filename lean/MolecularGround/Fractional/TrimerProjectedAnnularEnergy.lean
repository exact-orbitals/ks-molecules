module

public import MolecularGround.Fractional.TrimerReciprocalCutoff
public import MolecularGround.Analysis.LocalElliptic

/-! Compact projected energy estimate for a drift equation on an annulus. -/

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

private theorem kinetic_product {B θ : R3 → ℝ} (hB : IsTest B) (hθ : IsTest θ) :
    kinetic (fun x => θ x * B x) =
      (∫ x, B x ^ 2 * ∑ i, partialDeriv i θ x ^ 2) -
        ∫ x, θ x ^ 2 * (Δ B x * B x) := by
  have hTB : IsTest (fun x => θ x * B x) :=
    ⟨hθ.smooth.mul hB.smooth, hθ.compact.mul_right⟩
  have hI (i : Fin 3) : Integrable (fun x => partialDeriv i (fun y => θ y * B y) x ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hTB.integrable_partialDeriv_sq i
  have hJ (i : Fin 3) : Integrable (fun x => partialDeriv i θ x ^ 2 * B x ^ 2) := by
    have hT : IsTest (fun x => partialDeriv i θ x * B x) :=
      ⟨(hθ.partialDeriv i).smooth.mul hB.smooth, (hθ.partialDeriv i).compact.mul_right⟩
    have hC : Continuous (fun x => (partialDeriv i θ x * B x) ^ 2) := hT.smooth.continuous.pow 2
    have hInt := hC.integrable_of_hasCompactSupport (μ := volume)
      (hT.compact.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
    simpa only [mul_pow] using hInt
  have hE := hB.hasH2Laplacian_of_compact.sum_integral_sq_smul hθ
  have hD (i : Fin 3) (x : R3) :
      partialDeriv i (fun y => θ y * B y) x = θ x * partialDeriv i B x + partialDeriv i θ x * B x :=
    partialDeriv_mul (hθ.smooth.differentiable (by simp) x) (hB.smooth.differentiable (by simp) x) i
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, ← hD, Real.inner_apply] at hE
  simp only [kinetic, directionalEnergy, mul_comm (B _ ^ 2), Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hI i), integral_finsetSum _ (fun i _ => hJ i)]
  simpa only [mul_comm (Δ B _) (B _)] using hE

set_option maxHeartbeats 1200000 in
private theorem cutoff_drift_pairing {B θ : R3 → ℝ} (hB : IsTest B) (hθ : IsTest θ)
    {b : Fin 3 → R3 → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    (∫ x, θ x ^ 2 * B x * ∑ i, b i x * partialDeriv i B x) =
      -(1 / 2 : ℝ) * ∫ x, ∑ i,
        (θ x ^ 2 * partialDeriv i (b i) x + 2 * θ x * partialDeriv i θ x * b i x) * B x ^ 2 := by
  let a (i : Fin 3) := fun x => θ x ^ 2 * b i x
  have ha (i : Fin 3) : ContDiff ℝ ∞ (a i) := (hθ.smooth.pow 2).mul (hb i)
  have hd (i : Fin 3) (x : R3) : partialDeriv i (a i) x =
      θ x ^ 2 * partialDeriv i (b i) x + 2 * θ x * partialDeriv i θ x * b i x := by
    have ht := hθ.smooth.differentiable (by simp) x
    have ht' : DifferentiableAt ℝ (fun y => θ y * θ y) x := ht.mul ht
    simp only [a, pow_two]
    rw [partialDeriv_mul ht' ((hb i).differentiable (by simp) x), partialDeriv_mul ht ht]
    ring
  have hiL (i : Fin 3) : Integrable (fun x => a i x * partialDeriv i B x * B x) :=
    (((ha i).continuous.mul (hB.partialDeriv i).smooth.continuous).mul hB.smooth.continuous)
      |>.integrable_of_hasCompactSupport hB.compact.mul_left
  have hiR (i : Fin 3) : Integrable (fun x => partialDeriv i (a i) x * B x ^ 2) :=
    ((contDiff_partialDeriv (ha i) i).continuous.mul (hB.smooth.continuous.pow 2))
      |>.integrable_of_hasCompactSupport
        (hB.compact.comp_left (g := fun t : ℝ => t ^ 2) (by simp) |>.mul_left)
  have hPair (i : Fin 3) : (∫ x, a i x * partialDeriv i B x * B x) =
      -(1 / 2 : ℝ) * ∫ x, partialDeriv i (a i) x * B x ^ 2 := by
    have h := hB.hasH1Gradient.integral_partialDeriv_mul_sq_compact hB.compact (ha i) i
    simp only [Real.norm_eq_abs, sq_abs, Real.inner_apply, mul_assoc] at h ⊢
    linarith only [h]
  have hEq (x : R3) : θ x ^ 2 * B x * ∑ i, b i x * partialDeriv i B x =
      ∑ i, a i x * partialDeriv i B x * B x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [a]; ring
  rw [integral_congr_ae (ae_of_all _ hEq)]
  have hEqR : (fun x => ∑ i, (θ x ^ 2 * partialDeriv i (b i) x +
      2 * θ x * partialDeriv i θ x * b i x) * B x ^ 2) =
      fun x => ∑ i, partialDeriv i (a i) x * B x ^ 2 := by
    funext x
    exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => t * B x ^ 2) (hd i x).symm
  rw [hEqR, integral_finsetSum _ (fun i _ => hiL i), integral_finsetSum _ (fun i _ => hiR i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hPair i

set_option maxHeartbeats 1200000 in
/-- Integrating the projected equation by parts once more in the drift
term is what permits quadratic, rather than cubic, annular cost. -/
theorem projected_cutoff_energy_identity {B θ : R3 → ℝ} (hB : IsTest B) (hθ : IsTest θ)
    {b : Fin 3 → R3 → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    let S := fun x => Δ B x + ∑ i, b i x * partialDeriv i B x
    kinetic (fun x => θ x * B x) = ∫ x,
      B x ^ 2 * (∑ i, partialDeriv i θ x ^ 2) - θ x ^ 2 * (S x * B x) -
        (1 / 2 : ℝ) * (∑ i,
          (θ x ^ 2 * partialDeriv i (b i) x + 2 * θ x * partialDeriv i θ x * b i x) * B x ^ 2) := by
  let S := fun x => Δ B x + ∑ i, b i x * partialDeriv i B x
  let P := fun x => B x ^ 2 * ∑ i, partialDeriv i θ x ^ 2
  let J := fun x => θ x ^ 2 * (Δ B x * B x)
  let A := fun x => θ x ^ 2 * B x * ∑ i, b i x * partialDeriv i B x
  let T := fun x => θ x ^ 2 * (S x * B x)
  let Q := fun x => ∑ i,
      (θ x ^ 2 * partialDeriv i (b i) x + 2 * θ x * partialDeriv i θ x * b i x) * B x ^ 2
  have hIB {f : R3 → ℝ} (hf : Continuous f) : Integrable (fun x => f x * B x ^ 2) :=
    (hf.mul (hB.smooth.continuous.pow 2)).integrable_of_hasCompactSupport
      (hB.compact.comp_left (g := fun t : ℝ => t ^ 2) (by simp) |>.mul_left)
  have hIB' {f : R3 → ℝ} (hf : Continuous f) : Integrable (fun x => f x * B x) :=
    (hf.mul hB.smooth.continuous).integrable_of_hasCompactSupport hB.compact.mul_left
  have hθC := hθ.smooth.continuous
  have hbC (i : Fin 3) := (hb i).continuous
  have hdθC (i : Fin 3) := (hθ.partialDeriv i).smooth.continuous
  have hdBC (i : Fin 3) := (hB.partialDeriv i).smooth.continuous
  have hSum : Continuous (fun x => ∑ i, b i x * partialDeriv i B x) :=
    continuous_finsetSum _ fun i _ => (hbC i).mul (hdBC i)
  have hCt : Continuous (fun x => ∑ i, partialDeriv i θ x ^ 2) :=
    continuous_finsetSum _ fun i _ => (hdθC i).pow 2
  have hP : Integrable P := (hIB hCt).congr (ae_of_all _ fun x => mul_comm _ _)
  have hJ : Integrable J := by
    have hc : Continuous (fun x => θ x ^ 2 * Δ B x) :=
      (hθC.pow 2).mul hB.laplacian.smooth.continuous
    exact (hIB' hc).congr (ae_of_all _ fun x => mul_assoc _ _ _)
  have hA : Integrable A := by
    have hi := hIB' ((hθC.pow 2).mul hSum)
    exact hi.congr (ae_of_all _ fun x => by dsimp [A]; ring)
  have hT : Integrable T := by
    have hc : Continuous (fun x => θ x ^ 2 * S x) :=
      (hθC.pow 2).mul (hB.laplacian.smooth.continuous.add hSum)
    exact (hIB' hc).congr (ae_of_all _ fun x => mul_assoc _ _ _)
  have hQ : Integrable Q := integrable_finsetSum _ fun i _ =>
    hIB (((hθC.pow 2).mul (contDiff_partialDeriv (hb i) i).continuous).add
      ((continuous_const.mul hθC).mul (hdθC i) |>.mul (hbC i)))
  have hTadd : (∫ x, T x) = (∫ x, J x) + ∫ x, A x := by
    rw [← integral_add hJ hA]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [T, S, J, A]; ring
  have hDrift : (∫ x, A x) = -(1 / 2 : ℝ) * ∫ x, Q x := cutoff_drift_pairing hB hθ hb
  change kinetic (fun x => θ x * B x) = ∫ x, P x - T x - (1 / 2 : ℝ) * Q x
  rw [kinetic_product hB hθ]
  change (∫ x, P x) - (∫ x, J x) =
    ∫ x, ((P - T) x - (1 / 2 : ℝ) * Q x)
  rw [integral_sub (hP.sub hT) (hQ.const_mul (1 / 2 : ℝ))]
  change (∫ x, P x) - (∫ x, J x) =
    (∫ x, P x - T x) - ∫ x, (1 / 2 : ℝ) * Q x
  rw [integral_sub hP hT, integral_const_mul, hTadd, hDrift]
  ring

set_option maxHeartbeats 1200000 in
/-- The projected source and drift divergence on an annulus bound the
gradient of a cutoff carrier. Linear bump kinetic energy and cubic bump
mass then give quadratic cost in the outer annulus. -/
theorem projected_cutoff_energy_le {B θ : R3 → ℝ} (hB : IsTest B) (hθ : IsTest θ)
    {b : Fin 3 → R3 → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    {R M F D G : ℝ} (hR : 0 < R) (_hM : 0 ≤ M) (hF : 0 ≤ F) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hBand : ∀ x ∈ tsupport θ, |B x| ≤ M ∧
      |Δ B x + ∑ i, b i x * partialDeriv i B x| ≤ F / R ^ 2 ∧
      (∀ i, |b i x| ≤ D) ∧ |∑ i, partialDeriv i (b i) x| ≤ G / R) :
    kinetic (fun x => θ x * B x) ≤
      (M ^ 2 * (1 + D * R / 2)) * kinetic θ +
        (M * (F / R ^ 2) + M ^ 2 * (G / (2 * R) + (3 * D) / (2 * R))) * mass θ := by
  let S := fun x => Δ B x + ∑ i, b i x * partialDeriv i B x
  let E (x : R3) := ∑ i, partialDeriv i θ x ^ 2
  let A := M ^ 2 * (1 + D * R / 2)
  let C := M * (F / R ^ 2) + M ^ 2 * (G / (2 * R) + (3 * D) / (2 * R))
  let P (x : R3) := B x ^ 2 * E x - θ x ^ 2 * (S x * B x) -
    (1 / 2 : ℝ) * (∑ i,
      (θ x ^ 2 * partialDeriv i (b i) x + 2 * θ x * partialDeriv i θ x * b i x) * B x ^ 2)
  have hE : Integrable E := integrable_finsetSum _ fun i _ => by
    simpa only [Real.norm_eq_abs, sq_abs] using hθ.integrable_partialDeriv_sq i
  have hθI : Integrable (fun x => θ x ^ 2) := by
    have hC : Continuous (fun x => θ x ^ 2) := hθ.smooth.continuous.pow 2
    exact hC.integrable_of_hasCompactSupport (hθ.compact.comp_left (g := fun z : ℝ => z ^ 2) (by simp))
  have hP : Integrable P := by
    have hc : Continuous P := by
      unfold P E S
      have hcθ (i : Fin 3) := (hθ.partialDeriv i).smooth.continuous
      have hcb (i : Fin 3) := (hb i).continuous
      have hcS : Continuous (fun x => Δ B x + ∑ i, b i x * partialDeriv i B x) :=
        hB.laplacian.smooth.continuous.add (continuous_finsetSum _ fun i _ =>
          (hcb i).mul (hB.partialDeriv i).smooth.continuous)
      exact (((hB.smooth.continuous.pow 2).mul (continuous_finsetSum _ fun i _ => (hcθ i).pow 2)).sub
        ((hθ.smooth.continuous.pow 2).mul (hcS.mul hB.smooth.continuous))).sub
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((((hθ.smooth.continuous.pow 2).mul (contDiff_partialDeriv (hb i) i).continuous).add
            (((continuous_const.mul hθ.smooth.continuous).mul (hcθ i)).mul (hcb i))).mul
            (hB.smooth.continuous.pow 2))))
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hθ.compact.isCompact fun x hx => ?_)
    simp only [P, E, image_eq_zero_of_notMem_tsupport hx, partialDeriv_eq_zero_of_notMem_tsupport hx,
      zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
  have hPoint (x : R3) : P x ≤ A * E x + C * θ x ^ 2 := by
    by_cases hx : x ∈ tsupport θ
    · obtain ⟨hbx, hSx, hbD, hDiv⟩ := hBand x hx
      have hBB : B x ^ 2 ≤ M ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (B x)) hbx 2
      have hEx : 0 ≤ E x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs₁ : B x ^ 2 * E x ≤ M ^ 2 * E x := mul_le_mul_of_nonneg_right hBB hEx
      have hs₂ : -(S x * B x) ≤ (F / R ^ 2) * M := by
        calc
          _ ≤ |S x * B x| := neg_le_abs _
          _ = _ := abs_mul _ _
          _ ≤ _ := mul_le_mul hSx hbx (abs_nonneg _) (by positivity)
      have hd₁ : -(∑ i, partialDeriv i (b i) x) * B x ^ 2 ≤ (G / R) * M ^ 2 :=
        (mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hDiv) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hBB (div_nonneg hG hR.le))
      have hCross (i : Fin 3) :
          -(θ x * partialDeriv i θ x * b i x) * B x ^ 2 ≤
            (D * M ^ 2) * (θ x ^ 2 / (2 * R) + (R / 2) * partialDeriv i θ x ^ 2) := by
        have h0 : 0 ≤ θ x ^ 2 / (2 * R) + (R / 2) * partialDeriv i θ x ^ 2 := by positivity
        have hY : |θ x| * |partialDeriv i θ x| ≤
            θ x ^ 2 / (2 * R) + (R / 2) * partialDeriv i θ x ^ 2 := by
          apply (mul_le_mul_iff_right₀ (show 0 < 2 * R by positivity)).1
          have he :
              (2 * R) * (θ x ^ 2 / (2 * R) + (R / 2) * partialDeriv i θ x ^ 2) =
                θ x ^ 2 + R ^ 2 * partialDeriv i θ x ^ 2 := by
            field_simp [hR.ne']
          rw [he]
          have hsq := sq_nonneg (|θ x| - R * |partialDeriv i θ x|)
          rw [sub_sq, sq_abs, mul_pow, sq_abs] at hsq
          nlinarith
        calc
          _ ≤ |θ x * partialDeriv i θ x * b i x| * B x ^ 2 :=
            mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)
          _ = (|θ x| * |partialDeriv i θ x|) * |b i x| * B x ^ 2 := by rw [abs_mul, abs_mul]
          _ ≤ ((θ x ^ 2 / (2 * R) + (R / 2) * partialDeriv i θ x ^ 2) * D) * M ^ 2 :=
            mul_le_mul (mul_le_mul hY (hbD i) (abs_nonneg _) h0) hBB (sq_nonneg _) (mul_nonneg h0 hD)
          _ = _ := by ring
      have hm₂ := mul_le_mul_of_nonneg_left hs₂ (sq_nonneg (θ x))
      have hd₂ := mul_le_mul_of_nonneg_left hd₁ (show 0 ≤ θ x ^ 2 / 2 by positivity)
      have hcSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hCross i
      have heP : P x = B x ^ 2 * E x + θ x ^ 2 * -(S x * B x) +
            (θ x ^ 2 / 2) * (-(∑ i, partialDeriv i (b i) x) * B x ^ 2) +
            ∑ i, -(θ x * partialDeriv i θ x * b i x) * B x ^ 2 := by
        dsimp only [P]
        simp only [Fin.sum_univ_three]
        ring
      have heCross :
          (∑ i : Fin 3, D * M ^ 2 * (θ x ^ 2 / (2 * R) + (R / 2) * partialDeriv i θ x ^ 2)) =
            D * M ^ 2 * (3 * θ x ^ 2 / (2 * R) + (R / 2) * E x) := by
        simp only [E, Fin.sum_univ_three]
        ring
      rw [heCross] at hcSum
      rw [heP]
      dsimp [A, C]
      have he :
          M ^ 2 * E x + θ x ^ 2 * ((F / R ^ 2) * M) +
          (θ x ^ 2 / 2) * (G / R * M ^ 2) +
          D * M ^ 2 * (3 * θ x ^ 2 / (2 * R) + R / 2 * E x) =
          M ^ 2 * (1 + D * R / 2) * E x +
            (M * (F / R ^ 2) + M ^ 2 * (G / (2 * R) + 3 * D / (2 * R))) * θ x ^ 2 := by
        field_simp [hR.ne']
        ring
      exact (add_le_add (add_le_add (add_le_add hs₁ hm₂) hd₂) hcSum).trans_eq he
    · have hθ0 := image_eq_zero_of_notMem_tsupport hx
      simp only [P, E, hθ0, partialDeriv_eq_zero_of_notMem_tsupport hx, zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero, zero_mul, mul_zero, add_zero, sub_zero, le_refl]
  have hBound : (∫ x, P x) ≤ ∫ x, A * E x + C * θ x ^ 2 :=
    integral_mono hP ((hE.const_mul A).add (hθI.const_mul C)) hPoint
  rw [integral_add (hE.const_mul A) (hθI.const_mul C), integral_const_mul, integral_const_mul] at hBound
  rw [projected_cutoff_energy_identity hB hθ hb]
  exact hBound

private theorem projected_cutoff_mul_test {Ω : Set R3} {ζ f : R3 → ℝ}
    (hΩ : IsOpen Ω) (hζ : IsTest ζ) (hζΩ : tsupport ζ ⊆ Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    IsTest (fun x => ζ x * f x) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hζ.compact.mul_right⟩
  by_cases hx : x ∈ Ω
  · exact hζ.smooth.contDiffAt.mul (hf.contDiffAt (hΩ.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds (fun h => hx (hζΩ h))] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- The bounds in the compact projected estimate need only hold on the
support of the annular test. Local smoothness suffices for the carrier
and drift. -/
theorem projected_local_cutoff_energy_le {Ω : Set R3} (hΩ : IsOpen Ω) {B θ : R3 → ℝ}
    (hB : ContDiffOn ℝ ∞ B Ω) (hθ : IsTest θ) (hθΩ : tsupport θ ⊆ Ω)
    {b : Fin 3 → R3 → ℝ} (hb : ∀ i, ContDiffOn ℝ ∞ (b i) Ω)
    {R M F D G : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hF : 0 ≤ F) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hBand : ∀ x ∈ tsupport θ, |B x| ≤ M ∧
      |Δ B x + ∑ i, b i x * partialDeriv i B x| ≤ F / R ^ 2 ∧
      (∀ i, |b i x| ≤ D) ∧ |∑ i, partialDeriv i (b i) x| ≤ G / R) :
    kinetic (fun x => θ x * B x) ≤
      (M ^ 2 * (1 + D * R / 2)) * kinetic θ +
        (M * (F / R ^ 2) + M ^ 2 * (G / (2 * R) + (3 * D) / (2 * R))) * mass θ := by
  obtain ⟨ζ, hζ, hζΩ, _, V, hV, hθV, hζ1⟩ := exists_cutoff_eq_one hΩ hθ.compact.isCompact hθΩ
  let W := fun x => ζ x * B x
  let c := fun i x => ζ x * b i x
  have hW : IsTest W := projected_cutoff_mul_test hΩ hζ hζΩ hB
  have hc (i : Fin 3) : IsTest (c i) := projected_cutoff_mul_test hΩ hζ hζΩ (hb i)
  have hEq : (fun x => θ x * W x) = fun x => θ x * B x := by
    funext x
    by_cases hx : x ∈ tsupport θ
    · simp [W, hζ1 x (hθV hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← hEq]
  refine projected_cutoff_energy_le hW hθ (fun i => (hc i).smooth) hR hM hF hD hG fun x hx => ?_
  have hWB : W =ᶠ[𝓝 x] B :=
    Filter.Eventually.mono (hV.mem_nhds (hθV hx) : V ∈ 𝓝 x) fun y hy => by simp [W, hζ1 y hy]
  have hcb (i : Fin 3) : c i =ᶠ[𝓝 x] b i :=
    Filter.Eventually.mono (hV.mem_nhds (hθV hx) : V ∈ 𝓝 x) fun y hy => by simp [c, hζ1 y hy]
  have hDW (i : Fin 3) : partialDeriv i W x = partialDeriv i B x :=
    congrArg (fun L : R3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hWB.fderiv_eq
  have hDC (i : Fin 3) : partialDeriv i (c i) x = partialDeriv i (b i) x :=
    congrArg (fun L : R3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (hcb i).fderiv_eq
  have hWval : W x = B x := hWB.eq_of_nhds
  have hCval (i : Fin 3) : c i x = b i x := (hcb i).eq_of_nhds
  have hLap := (InnerProductSpace.laplacian_congr_nhds hWB).eq_of_nhds
  simpa only [hWval, hCval, hDW, hDC, hLap] using hBand x hx

/-- On the plateau of an enlarged annular cutoff, the projected
gradient costs at most a fixed multiple of the squared annulus radius. -/
theorem projected_annular_gradient_le {Ω U V : Set R3} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hU : U ⊆ V) (hUm : MeasurableSet U) {B θ : R3 → ℝ} (hB : ContDiffOn ℝ ∞ B Ω)
    (hθ : IsTest θ) (hθΩ : tsupport θ ⊆ Ω) (hθ1 : ∀ x ∈ V, θ x = 1)
    {b : Fin 3 → R3 → ℝ} (hb : ∀ i, ContDiffOn ℝ ∞ (b i) Ω)
    {R M F D G K W : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hK : 0 ≤ K) (hW : 0 ≤ W)
    (hθK : kinetic θ ≤ K * R) (hθW : mass θ ≤ W * R ^ 3)
    (hBand : ∀ x ∈ tsupport θ, |B x| ≤ M ∧
      |Δ B x + ∑ i, b i x * partialDeriv i B x| ≤ F / R ^ 2 ∧
      (∀ i, |b i x| ≤ D) ∧ |∑ i, partialDeriv i (b i) x| ≤ G / R) :
    (∫ x in U, ∑ i, partialDeriv i B x ^ 2) ≤
      (M ^ 2 * (1 + D / 2) * K +
        (M * F + M ^ 2 * (G / 2 + (3 * D) / 2)) * W) * R ^ 2 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let f := fun x => θ x * B x
  have hf : IsTest f := projected_cutoff_mul_test hΩ hθ hθΩ hB
  have hI : Integrable (fun x => ∑ i, partialDeriv i f x ^ 2) volume :=
    integrable_finsetSum _ fun i _ => by
      simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_partialDeriv_sq i
  have hP : (∫ x in U, ∑ i, partialDeriv i B x ^ 2) ≤ kinetic f := by
    have he (x : R3) (hx : x ∈ U) : ∑ i, partialDeriv i B x ^ 2 = ∑ i, partialDeriv i f x ^ 2 := by
      have hfb : f =ᶠ[𝓝 x] B :=
        Filter.Eventually.mono (hV.mem_nhds (hU hx) : V ∈ 𝓝 x) fun y hy => by simp [f, hθ1 y hy]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => t ^ 2)
        (congrArg (fun L : R3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hfb.fderiv_eq).symm
    rw [setIntegral_congr_fun hUm he]
    exact setIntegral_le_integral hI (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hE := projected_local_cutoff_energy_le hΩ hB hθ hθΩ hb hR0 hM hF hD hG hBand
  refine hP.trans (hE.trans ?_)
  have hMul₁ := mul_le_mul_of_nonneg_left hθK (show 0 ≤ M ^ 2 * (1 + D * R / 2) by positivity)
  have hMul₂ := mul_le_mul_of_nonneg_left hθW
    (show 0 ≤ M * (F / R ^ 2) + M ^ 2 * (G / (2 * R) + (3 * D) / (2 * R)) by positivity)
  refine (add_le_add hMul₁ hMul₂).trans ?_
  have hR' : R ≤ R ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hR' (show 0 ≤ M ^ 2 * K by positivity)
  have h2 := mul_le_mul_of_nonneg_left hR' (show 0 ≤ M * F * W by positivity)
  have hEq :
      M ^ 2 * (1 + D * R / 2) * (K * R) +
          (M * (F / R ^ 2) + M ^ 2 * (G / (2 * R) + 3 * D / (2 * R))) * (W * R ^ 3) =
        (M ^ 2 * K) * R + (M * F * W) * R +
          (M ^ 2 * (D / 2) * K + M ^ 2 * (G / 2 + 3 * D / 2) * W) * R ^ 2 := by
    field_simp [hR0.ne']
    ring
  rw [hEq]
  nlinarith only [h1, h2]

end MolecularGround.Fractional.ReciprocalCrossing
