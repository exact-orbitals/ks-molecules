module

public import MolecularGround.Fractional.TrimerNeutralCentroidBarrier
public import MolecularGround.Fractional.TrimerNearestBarrierLaplacian
public import MolecularGround.Fractional.TrimerSignedEvenChart

/-! A sum of translated corrected radial weights pays the actual
signed equation's external source with the matching-sphere amplitude. -/

open Set Topology
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- At radius at least R the distances to old sites are at least R−D.
The radial corrections are therefore nonnegative on the whole exterior. -/
def signedDifferenceBarrier (D R κ p A B : ℝ) (s : Fin 3 → R3) (x : R3) : ℝ :=
  ∑ i, centroidBarrier κ p A B (R - D) (x - s i)

private theorem signedDifferenceBarrier_laplacian {D R κ p A B : ℝ}
    (s : Fin 3 → R3) {x : R3} (hxs : ∀ i, x ≠ s i) :
    Δ (signedDifferenceBarrier D R κ p A B s) x =
      ∑ i, Δ (centroidBarrier κ p A B (R - D)) (x - s i) := by
  let q := fun i (y : R3) => centroidBarrier κ p A B (R - D) (y - s i)
  have hs (i : Fin 3) : ContDiffAt ℝ 2 (q i) x := by
    have h0 : x - s i ∈ ({0}ᶜ : Set R3) := sub_ne_zero.mpr (hxs i)
    have h := (centroidBarrier_smooth κ p A B (R - D)).contDiffAt
      (isOpen_compl_singleton.mem_nhds h0)
    exact (h.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp x (contDiffAt_id.sub contDiffAt_const)
  have hL (i : Fin 3) : Δ (q i) x = Δ (centroidBarrier κ p A B (R - D)) (x - s i) := by
    simp only [q,sub_eq_add_neg,laplacian_translate]
  have he : signedDifferenceBarrier D R κ p A B s = q 0 + q 1 + q 2 := by
    funext z
    simp [signedDifferenceBarrier, q, Fin.sum_univ_three]
  rw [he,Fin.sum_univ_three]
  have hAdd : Δ (q 0 + q 1 + q 2) x = Δ (q 0 + q 1) x + Δ (q 2) x :=
    ((hs 0).add (hs 1)).laplacian_add (hs 2)
  rw [hAdd, (hs 0).laplacian_add (hs 1), hL, hL, hL]

/-- A matching-sphere relative error can be enlarged by a quantity of
order D/R to give a nonnegative signed inhomogeneous supersolution. -/
theorem signedDifferenceBarrier_bounds {D R κ C A ε : ℝ}
    (hD : 1 ≤ D) (hR : 2 * D + 8 ≤ R)
    (hκ : κ ∈ Icc (1 / 2 : ℝ) 2) (hC : 0 ≤ C) (_hε : 0 ≤ ε) (hεA : ε ≤ A)
    (hA : A ≤ 1) (hBA : 32 * (C + 2) * D ≤ A * (R - D))
    (s : Fin 3 → R3) (hs : ∀ i, ‖s i‖ ≤ D) :
    let p := κ⁻¹ - 1
    let B := 32 * (C + 2) * D
    let S := fun x : R3 => ∑ i, radialSiteWeight κ p ‖x - s i‖
    let q := signedDifferenceBarrier D R κ p A B s
    ContinuousOn q {x | R ≤ ‖x‖} ∧ ContDiffOn ℝ ∞ q {x | R < ‖x‖} ∧
    (∀ x, R ≤ ‖x‖ → ε * S x ≤ q x ∧ q x ≤ 2 * A * S x ∧ 0 ≤ q x) ∧
    ∀ x, R < ‖x‖ →
      Δ q x ≤ 2 * ((κ ^ 2 / 2 - 1 / ‖x‖) * q x - C * D * S x / ‖x‖ ^ 2) := by
  intro p B S q
  let Rₛ := R - D
  let K := 2 * D + 4 * C * D / A
  have hκ0 : 0 < κ := by linarith [hκ.1]
  have hD0 : 0 < D := by linarith
  have hRₛ : 0 < Rₛ := by dsimp [Rₛ]; linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hA0 : 0 < A := by
    by_contra! h
    exact hB.not_ge (hBA.trans (mul_nonpos_of_nonpos_of_nonneg h hRₛ.le))
  have hp : |p| ≤ 1 := signedEvenRectangle_power hκ
  have hpR : 2 * |p| ≤ κ * Rₛ := by
    have hRₛ4 : 4 ≤ Rₛ := by dsimp [Rₛ]; linarith
    have H := mul_le_mul hκ.1 hRₛ4 (by norm_num : (0 : ℝ) ≤ 4) hκ0.le
    linarith [H]
  have hpp : |p * (p + 1)| ≤ 2 := by
    rw [abs_mul]
    have h : |p + 1| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    exact (mul_le_mul hp h
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hBK : 2 * A * (K + |p * (p + 1)| / 2) ≤ B * (κ / 2) := by
    have hL : 2 * A * (K + |p * (p + 1)| / 2) ≤ 4 * D + 8 * C * D + 2 := by
      have he : 2 * A * (K + |p * (p + 1)| / 2) =
          4 * D * A + 8 * C * D + A * |p * (p + 1)| := by
        dsimp [K]
        field_simp [hA0.ne']
        ring
      rw [he]
      have h1 := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 4 * D)
      have h2 := mul_le_mul hA hpp (abs_nonneg _) zero_le_one
      linarith
    have hH := mul_le_mul_of_nonneg_left hκ.1 (show 0 ≤ B / 2 by positivity)
    dsimp [B] at hH ⊢
    nlinarith [hL]
  have hRadius (x : R3) (hx : R ≤ ‖x‖) (i : Fin 3) :
      Rₛ ≤ ‖x - s i‖ ∧ ‖x - s i‖ ≤ 2 * ‖x‖ ∧ |‖x - s i‖ - ‖x‖| ≤ D := by
    have h := (abs_norm_sub_norm_le (x - s i) x).trans (by simpa [norm_neg] using hs i)
    obtain ⟨h1,h2⟩ := abs_le.mp h
    exact ⟨by dsimp [Rₛ]; linarith,by linarith,h⟩
  have hSmooth (i : Fin 3) :
      ContDiffOn ℝ ∞ (fun x : R3 => centroidBarrier κ p A B Rₛ (x - s i))
        {x | R ≤ ‖x‖} := by
    refine (centroidBarrier_smooth κ p A B Rₛ).comp
      (contDiff_id.sub contDiff_const).contDiffOn fun x hx => ?_
    exact norm_pos_iff.mp (hRₛ.trans_le (hRadius x hx i).1)
  have hQ : ContDiffOn ℝ ∞ q {x | R ≤ ‖x‖} := ContDiffOn.sum fun i _ => hSmooth i
  have hWeighted (x : R3) (hx : R ≤ ‖x‖) (i : Fin 3) :
      let wi := radialSiteWeight κ p ‖x - s i‖
      let bi := centroidBarrier κ p A B Rₛ (x - s i)
      A * wi ≤ bi ∧ bi ≤ 2 * A * wi ∧ 0 ≤ bi := by
    intro wi bi
    have hi := (hRadius x hx i).1
    have hri := hRₛ.trans_le hi
    have hw : 0 < wi := radialSiteWeight_pos hri
    have hh := centroidBarrier_factor_bounds hRₛ hi hB.le hBA
    have he : bi = wi * (A + B * (1 / Rₛ - 1 / ‖x - s i‖)) := by
      unfold bi centroidBarrier wi
      rw [radialSiteWeight_eq_carrier hri]
    rw [he]
    exact ⟨by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh.1 hw.le,
      by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh.2 hw.le,
      mul_nonneg hw.le (hA0.le.trans hh.1)⟩
  refine ⟨hQ.continuousOn,hQ.mono (fun x hx => (show R < ‖x‖ from hx).le),fun x hx => ?_,fun x hx => ?_⟩
  · dsimp only [q,signedDifferenceBarrier,S]
    rw [Finset.mul_sum,Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ => ?_,Finset.sum_le_sum fun i _ => (hWeighted x hx i).2.1,
      Finset.sum_nonneg fun i _ => (hWeighted x hx i).2.2⟩
    exact (mul_le_mul_of_nonneg_right hεA
      (radialSiteWeight_pos (hRₛ.trans_le (hRadius x hx i).1)).le).trans (hWeighted x hx i).1
  · let r := ‖x‖
    let V := κ ^ 2 / 2 - 1 / r
    have hr : 0 < r := by dsimp [r]; linarith
    have hx' : R ≤ ‖x‖ := hx.le
    have hi (i : Fin 3) : x - s i ≠ 0 := norm_pos_iff.mp (hRₛ.trans_le (hRadius x hx' i).1)
    have hOne (i : Fin 3) :
        Δ (centroidBarrier κ p A B Rₛ) (x - s i) ≤
          2 * (V * centroidBarrier κ p A B Rₛ (x - s i) -
            C * D * radialSiteWeight κ p ‖x - s i‖ / r ^ 2) := by
      let ri := ‖x - s i‖
      let bi := centroidBarrier κ p A B Rₛ (x - s i)
      let wi := radialSiteWeight κ p ri
      obtain ⟨hriR,hri2,hriD⟩ := hRadius x hx' i
      have hri := hRₛ.trans_le hriR
      have hs₁ := centroidBarrier_supersolution (I := κ ^ 2 / 2) hκ0 rfl rfl hRₛ
        hA0.le hB.le hBA hpR hBK hriR
      have hGeo : 1 / r - 1 / ri ≤ 2 * D / ri ^ 2 := by
        have hRaw := (abs_le.mp hriD).2
        have H : (ri - r) * ri ≤ 2 * D * r :=
          (mul_le_mul_of_nonneg_right hRaw hri.le).trans
            (by nlinarith [mul_le_mul_of_nonneg_left hri2 hD0.le])
        have he : 1 / r - 1 / ri = (ri - r) / (r * ri) := by
          have hn : ri ≠ 0 := hri.ne'
          field_simp [hr.ne',hn]
        rw [he]
        apply (div_le_div_iff₀ (mul_pos hr hri) (sq_pos_of_pos hri)).2
        nlinarith only [mul_le_mul_of_nonneg_right H hri.le]
      have hOp : κ ^ 2 / 2 - 1 / ri - K / ri ^ 2 ≤ V - (4 * C * D / A) / ri ^ 2 := by
        dsimp only [V,K]
        rw [add_div]
        linarith
      have hW := hWeighted x hx' i
      have hS₂ := mul_le_mul_of_nonneg_right hOp hW.2.2
      have hPay : C * D * wi / r ^ 2 ≤ (4 * C * D / A) / ri ^ 2 * bi := by
        have hq₁ : 0 ≤ wi := (radialSiteWeight_pos hri).le
        have H := mul_le_mul_of_nonneg_left hW.1
          (by positivity : 0 ≤ (4 * C * D / A) / ri ^ 2)
        refine le_trans ?_ H
        have he : (4 * C * D / A) / ri ^ 2 * (A * wi) = 4 * (C * D * wi) / ri ^ 2 := by
          field_simp [hA0.ne',hri.ne']
        rw [he]
        have hSq : ri ^ 2 ≤ 4 * r ^ 2 := by
          nlinarith [pow_le_pow_left₀ hri.le hri2 2]
        apply (div_le_div_iff₀ (sq_pos_of_pos hr) (sq_pos_of_pos hri)).2
        nlinarith only [mul_le_mul_of_nonneg_left hSq (show 0 ≤ C * D * wi by positivity)]
      exact hs₁.trans (by dsimp only [bi,wi] at hS₂ hPay ⊢; nlinarith [hS₂,hPay])
    rw [signedDifferenceBarrier_laplacian s (fun i => sub_ne_zero.mp (hi i))]
    refine (Finset.sum_le_sum fun i _ => hOne i).trans_eq ?_
    simp only [q,signedDifferenceBarrier,S,Fin.sum_univ_three,Rₛ,V,r]
    ring

end MolecularGround.Fractional.ReciprocalCrossing
