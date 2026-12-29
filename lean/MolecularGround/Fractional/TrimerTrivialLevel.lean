module

public import MolecularGround.Fractional.TrimerLevelBounds

/-! Independence of the trivial level from the fixed isolation radius. -/

open MeasureTheory Filter
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.LocalizedGap

open LowSpectrum

variable {D : ℝ} {g : EquilateralTrimer D} {G J : LocalizedGap}
    {H : HeatResolvent g.molecule} {hD : 384*G.R ≤ D} {hJ : 384*J.R ≤ D}

theorem trivial_unique (P : G.BlockLabels g H hD) (Q : J.BlockLabels g H hJ)
    (hj : J.level ≤ G.level) :
    G.energy g H hD (some none) = J.energy g H hJ (some none) := by
  let V : HeatSpace := Q.t
  let r := (J.root g H hJ (some none)).re
  let s := (G.root g H hD (some none)).re
  have hv : H.B V = (r:ℂ) • V := J.real_eigen g H _ Q.tn _ Q.te
  have ht : H.B P.t = (s:ℂ) • (P.t : HeatSpace) := G.real_eigen g H _ P.tn _ P.te
  have hn : ‖V‖ = 1 := Q.tn
  have hr : r ≠ 0 := by
    intro h
    rw [h,Complex.ofReal_zero,zero_smul] at hv
    have hz := H.injective (hv.trans (map_zero _).symm)
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  let A := positivePart H.B (H.c+G.level)
  have hne : A V ≠ 0 := by
    intro hz
    let F := (↑(r⁻¹):ℂ) • V
    have hF : A F = 0 := by unfold F; rw [map_smul,hz,smul_zero]
    have hf : H.B F = V := by
      unfold F
      rw [map_smul,hv,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hr,Complex.ofReal_one,one_smul]
    have hi := polynomial_nonpos _ _ H.positive hF
    rw [polynomial_value _ _ H.positive,hf,hn,one_pow,mul_one] at hi
    have he : (⟪F,V⟫_ℂ).re = r⁻¹ := by
      unfold F
      rw [inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,hn]; simp
    have hl : r⁻¹-H.c ≤ J.level - J.margin := Q.uniform_margin (some none)
    linarith [J.margin_pos]
  have hp : SymmetricWave g.molecule (A V) :=
    symmetric_positive (H := H) (v := V) Q.tp _
  obtain ⟨a,ha⟩ := P.symmetric_line ⟨A V,V,rfl⟩ hp
  change A V = _ at ha
  have h1 : H.B (A V) = (s:ℂ) • A V := by rw [ha,map_smul,ht,smul_comm]
  have h2 : A (H.B V) = H.B (A V) :=
    DFunLike.congr_fun (HeatResolvent.positive_commute H.B H.B (H.c+G.level) (Commute.refl _)).eq V
  rw [h1,hv,map_smul] at h2
  have he : r = s := Complex.ofReal_injective (smul_left_injective ℂ hne h2)
  change s⁻¹-H.c = r⁻¹-H.c
  rw [he]

theorem eventually_trivial_upper (G : LocalizedGap) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (H : HeatResolvent g.molecule)
      (hD : 384*G.R ≤ D), G.BlockLabels g H hD →
      G.energy g H hD (some none) ≤ -3/2 + ε := by
  obtain ⟨J,hJ,hj⟩ := exists_radialGap (max G.R ε⁻¹)
  have hr := (max_le_iff.mp hJ).1
  have he := (max_le_iff.mp hJ).2
  have hl : J.level ≤ G.level := add_le_add le_rfl
    (one_div_le_one_div_of_le (by have := G.radius_pos; positivity) (by linarith))
  have hle : J.level ≤ -3/2+ε := by
    apply add_le_add le_rfl
    rw [one_div,inv_le_comm₀ (by have := J.radius_pos; positivity) hε]
    linarith [J.radius_pos]
  filter_upwards [eventually_ge_atTop (384*J.R)] with D h g H hD P
  obtain ⟨Q⟩ := J.block_labels g H h hj
  rw [trivial_unique P Q hl]
  linarith [Q.uniform_margin (some none),J.margin_pos]

end MolecularGround.Fractional.Trimer.LocalizedGap
