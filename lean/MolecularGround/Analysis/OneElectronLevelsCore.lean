module

public import MolecularGround.Analysis.ExteriorEstimate
public import MolecularGround.Analysis.OneElectronSpectral

/-!
# Finitely many levels

A sequence of orthonormal eigenfunctions with converging negative energies would have a convergent
subsequence, by the estimate outside a ball and local compactness. So there is none.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround

/-- A bound state is an eigenfunction of `(h + c)⁻¹`. -/
lemma IsBoundState.shiftedInverse_eq {mol : Molecule} {c b : ℝ}
    {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 volume}
    (hB : IsShiftedInverse mol c B) {u : R3 → ℂ} (hu : IsBoundState mol b u) :
    B ((b+c : ℝ) • hu.memLp.toLp u) = hu.memLp.toLp u := by
  let U := hu.memLp.toLp u
  apply (hB.eq_iff _ _).2
  intro η hη
  have h1 : Integrable (fun y => (mol.oneElectron η y - b * η y) • U y) :=
    L2Limit.integrable_smul (hη.oneElectron_memLp mol b) (Lp.memLp U)
  have h2 : Integrable (fun y => ((b+c)*η y) • U y) :=
    L2Limit.integrable_smul (hη.memLp.const_smul (b+c)) (Lp.memLp U)
  have he : (fun y => (mol.oneElectron η y + c*η y) • U y) =
      fun y => (mol.oneElectron η y-b*η y) • U y + ((b+c)*η y) • U y := by
    funext y
    rw [← add_smul]
    congr 1
    ring
  rw [he,integral_add h1 h2]
  have hz : (∫ y, (mol.oneElectron η y - b*η y) • U y) = 0 := by
    rw [← hu.equation η hη]
    exact integral_congr_ae (hu.memLp.coeFn_toLp.mono fun y hy => by
      change (mol.oneElectron η y-b*η y) • U y = _
      rw [hy])
  rw [hz,zero_add]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (b+c : ℝ) U] with y hy
  rw [hy]
  change ((b+c)*η y) • U y = η y • ((b+c) • U y)
  rw [mul_smul,smul_comm]

lemma IsBoundState.hasH2_of_inverse {mol : Molecule} {c b : ℝ}
    {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 volume}
    (hB : IsShiftedInverse mol c B) {u : R3 → ℂ} (hu : IsBoundState mol b u) :
    ∃ g, HasH2Laplacian u g (fun y => (-2*(mol.potential y+b)) • u y) := by
  let U := hu.memLp.toLp u
  let f := (b+c : ℝ) • U
  obtain ⟨g,hg⟩ := hB.exists_isFormSolution f
  have he : B f = U := hu.shiftedInverse_eq hB
  rw [he] at hg
  have h := hg.hasH2Laplacian (Lp.memLp f)
  have hP : (fun y => (-2*(mol.potential y+b)) • u y) =ᵐ[volume]
      fun y => (2*c) • U y - (2:ℝ) • mol.potential y • U y - (2:ℝ) • f y := by
    filter_upwards [hu.memLp.coeFn_toLp,Lp.coeFn_smul (b+c : ℝ) U] with y hy hf
    rw [hf]
    change (-2*(mol.potential y+b)) • u y =
      (2*c) • U y - (2:ℝ) • mol.potential y • U y - (2:ℝ) • ((b+c) • U y)
    rw [hy]
    module
  refine ⟨g, ⟨h.hasH1Gradient.congr_ae hu.memLp.coeFn_toLp.symm,
    h.memLp_laplacian.ae_eq hP.symm, fun η hη => ?_⟩⟩
  rw [← show (∫ y, η y • ((2*c) • U y - (2:ℝ) • mol.potential y • U y - (2:ℝ) • f y)) =
    ∫ y, η y • ((-2*(mol.potential y+b)) • u y) from
      integral_congr_ae (hP.symm.mono fun y hy => congrArg (η y • ·) hy), ← h.weak η hη]
  exact integral_congr_ae (hu.memLp.coeFn_toLp.symm.mono fun y hy => congrArg (_ • ·) hy)

lemma IsBoundState.toLp_ne_zero {mol : Molecule} {b : ℝ} {u : R3 → ℂ}
    (hu : IsBoundState mol b u) : hu.memLp.toLp u ≠ 0 := by
  intro h
  have hz := hu.memLp.coeFn_toLp
  rw [h] at hz
  have he := hz.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  exact hu.ne_zero ((hu.continuous.ae_eq_iff_eq volume continuous_const).mp he)

lemma IsBoundState.shifted_pos {mol : Molecule} {c b : ℝ}
    {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 volume}
    (hB : IsShiftedInverse mol c B) {u : R3 → ℂ} (hu : IsBoundState mol b u) : 0 < b+c := by
  let U := hu.memLp.toLp u
  have h := hu.shiftedInverse_eq hB
  have h' : ((b+c : ℝ) : ℂ) • B U = U := by
    change B ((b+c : ℝ) • U) = U at h
    calc ((b+c : ℝ) : ℂ) • B U = B ((b+c : ℝ) • U) :=
        (B.map_smul_of_tower (b+c : ℝ) U).symm
      _ = U := h
  have hU : 0 < ‖U‖ := norm_pos_iff.mpr hu.toLp_ne_zero
  have hP := hB.isPositive.2 U
  have hEq := congrArg (fun v => (inner ℂ v U).re) h'
  rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re] at hEq
  have hRe : (((b+c : ℝ) : ℂ)).re = b+c := rfl
  have hIm : (((b+c : ℝ) : ℂ)).im = 0 := rfl
  rw [hRe,hIm,zero_mul,sub_zero,show (inner ℂ U U).re = ‖U‖^2 from
    (norm_sq_eq_re_inner (𝕜 := ℂ) U).symm] at hEq
  change 0 ≤ (inner ℂ (B U) U).re at hP
  have hh : 0 < (b+c)* (inner ℂ (B U) U).re := by rw [hEq]; exact sq_pos_of_pos hU
  exact pos_of_mul_pos_left hh hP

lemma IsBoundState.energy_lower {mol : Molecule} {c b : ℝ} (hc : 0 < c)
    {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 volume}
    (hB : IsShiftedInverse mol c B) {u : R3 → ℂ} (hu : IsBoundState mol b u) :
    -c/2 ≤ b := by
  let U := hu.memLp.toLp u
  have h := hu.shiftedInverse_eq hB
  have hU : 0 < ‖U‖ := norm_pos_iff.mpr hu.toLp_ne_zero
  have hpos := hu.shifted_pos hB
  have h1 := B.le_opNorm ((b+c : ℝ) • U)
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos hpos] at h1
  have h2 := mul_le_mul_of_nonneg_right hB.norm_le
    (mul_nonneg hpos.le (norm_nonneg U))
  have h3 : 1 ≤ (2/c)*(b+c) := by
    apply (le_of_mul_le_mul_right ?_ hU)
    nlinarith
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,one_mul] at h3
  linarith

lemma IsBoundState.orthogonal_of_inverse {mol : Molecule} {c b b' : ℝ}
    {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 volume}
    (hB : IsShiftedInverse mol c B) {u v : R3 → ℂ}
    (hu : IsBoundState mol b u) (hv : IsBoundState mol b' v) (hbb : b ≠ b') :
    inner ℂ (hu.memLp.toLp u) (hv.memLp.toLp v) = 0 := by
  let U := hu.memLp.toLp u
  let V := hv.memLp.toLp v
  have hu' := hu.shiftedInverse_eq hB
  have hv' := hv.shiftedInverse_eq hB
  have he := hB.isPositive.1 ((b+c : ℝ) • U) ((b'+c : ℝ) • V)
  change inner ℂ (B ((b+c : ℝ) • U)) ((b'+c : ℝ) • V) =
    inner ℂ ((b+c : ℝ) • U) (B ((b'+c : ℝ) • V)) at he
  rw [hu',hv', RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left,inner_smul_right,RCLike.conj_ofReal] at he
  change ((b'+c : ℝ) : ℂ) * inner ℂ U V = ((b+c : ℝ) : ℂ) * inner ℂ U V at he
  push_cast at he
  have hz : ((b' : ℂ)-(b : ℂ))*inner ℂ U V = 0 := by linear_combination he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hbb.symm))


lemma exists_exterior_unweighted (mol : Molecule) {c : ℝ} (hc : c < 0) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ b ≤ c, ∀ {u l : R3 → ℂ} {g : Fin 3 → R3 → ℂ},
      HasH2Laplacian u g l →
      (∑ i, ∫ y, ‖g i y‖^2) + ∫ y, ‖u y‖^2 ≤
        C*((∫ y, ‖mol.residual b u l y‖^2) + ∫ y in Metric.ball 0 R, ‖u y‖^2) := by
  obtain ⟨C,R,hC,h⟩ := exists_exterior_estimate mol (L₀ := c) (t := 0) (by linarith)
  refine ⟨C,R,hC,fun b hb u l g hu => ?_⟩
  have hD : ∀ (i : Fin 3) (x : R3), partialDeriv i (fun _ : R3 => (1:ℝ)) x = 0 := by
    intro i x
    simp [partialDeriv]
  have ha : IsBoundedSmooth (fun _ : R3 => (1:ℝ)) :=
    ⟨contDiff_const,⟨1,fun x => by norm_num⟩,⟨0,fun i x => by rw [hD,abs_zero]⟩⟩
  have he := h b hb hu ha (by intro x; simp [hD])
  simpa only [mulGradient,hD,one_smul,zero_smul,add_zero] using he

lemma residual_eigen_zero (mol : Molecule) (b : ℝ) (u : R3 → ℂ) :
    mol.residual b u (fun y => (-2 * (mol.potential y+b)) • u y) = 0 := by
  funext y
  simp only [Molecule.residual, Pi.zero_apply]
  module

lemma residual_eigen_difference (mol : Molecule) (b b' : ℝ) (u v : R3 → ℂ) :
    mol.residual b (fun y => u y-v y)
      (fun y => (-2*(mol.potential y+b)) • u y - (-2*(mol.potential y+b')) • v y) =
    fun y => (b-b') • v y := by
  funext y
  simp only [Molecule.residual]
  module

/-- There is no orthonormal sequence of bound states whose energies converge to a negative number.
-/
theorem no_separated_negative_sequence (hLC : LocalCompactness) (mol : Molecule)
    {c : ℝ} (hc : c < 0) (b : ℕ → ℝ) (hb : ∀ k, b k ≤ c)
    {e : ℝ} (he : Tendsto b atTop (𝓝 e)) (u : ℕ → R3 → ℂ)
    (g : ℕ → Fin 3 → R3 → ℂ)
    (hu : ∀ k, HasH2Laplacian (u k) (g k) (fun y => (-2*(mol.potential y+b k)) • u k y))
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ k, (∫ y, ‖u k y‖^2) ≤ M)
    (hsep : ∀ i j, i ≠ j → 1 ≤ ∫ y, ‖u i y-u j y‖^2) : False := by
  obtain ⟨C,R,hC,hExt⟩ := exists_exterior_unweighted mol hc
  have hloc_mass {w : R3 → ℂ} (hw : MemLp w 2 volume) :
      (∫ x in Metric.ball 0 R, ‖w x‖^2) ≤ ∫ x, ‖w x‖^2 :=
    setIntegral_le_integral (hw.integrable_norm_pow two_ne_zero) (ae_of_all _ fun _ => sq_nonneg _)
  have hgrad : ∀ k i, (∫ y, ‖g k i y‖^2) ≤ C*M := by
    intro k i
    have h := hExt (b k) (hb k) (hu k)
    simp only [residual_eigen_zero,Pi.zero_apply,norm_zero,zero_pow two_ne_zero,integral_zero,zero_add] at h
    have h' := mul_le_mul_of_nonneg_left ((hloc_mass (hu k).hasH1Gradient.memLp).trans (hm k)) hC
    have hs : (∫ y, ‖g k i y‖^2) ≤ ∑ j, ∫ y, ‖g k j y‖^2 :=
      Finset.single_le_sum (f := fun j => ∫ y, ‖g k j y‖^2) (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
    have h0 : 0 ≤ ∫ y, ‖u k y‖^2 := by positivity
    linarith
  let D : NNReal := ⟨max (√M) (√(C*M)),le_trans (Real.sqrt_nonneg _) (le_max_left _ _)⟩
  have hnorm {w : R3 → ℂ} (hw : MemLp w 2 volume) (h : (∫ x, ‖w x‖^2) ≤ (D : ℝ)^2) :
      eLpNorm w 2 volume ≤ D := by
    rw [← ENNReal.ofReal_toReal hw.eLpNorm_ne_top, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_pow_le_pow_left₀ two_ne_zero D.property
    rwa [toReal_eLpNorm_sq hw]
  obtain ⟨φ,w,hφ,hw,ht⟩ := hLC 3 u g D (fun k => (hu k).hasH1Gradient)
    (fun k => ⟨hnorm (hu k).hasH1Gradient.memLp ((hm k).trans (by
      rw [← Real.sq_sqrt hM]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)),
      fun i => hnorm ((hu k).hasH1Gradient.memLp_gradient i) ((hgrad k i).trans (by
        rw [← Real.sq_sqrt (mul_nonneg hC hM)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2))⟩)
  let μ := volume.restrict (Metric.ball (0 : R3) R)
  have t0 := ht R
  have t1 : Tendsto (fun k => eLpNorm (u (φ (k+1)) - w) 2 μ) atTop (𝓝 0) :=
    t0.comp (tendsto_add_atTop_nat 1)
  have t2 : Tendsto (fun k => eLpNorm (u (φ k) - u (φ (k+1))) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using t0.add t1) (Eventually.of_forall fun k => by positivity) (Eventually.of_forall fun k => ?_)
    have hh := eLpNorm_sub_le (f := u (φ k)-w) (g := u (φ (k+1))-w)
      (p := 2) (μ := μ) (by norm_num)
    have he' : u (φ k)-w-(u (φ (k+1))-w) = u (φ k)-u (φ (k+1)) := by abel
    rwa [he'] at hh
  have t3 : Tendsto (fun k => ∫ x, ‖u (φ k) x-u (φ (k+1)) x‖^2 ∂μ) atTop (𝓝 0) := by
    have hh := ((ENNReal.tendsto_toReal (a := 0) (by simp)).comp t2).pow 2
    have hE : ∀ k, (eLpNorm (u (φ k)-u (φ (k+1))) 2 μ).toReal ^ 2 =
        ∫ x, ‖u (φ k) x-u (φ (k+1)) x‖^2 ∂μ := fun k =>
      toReal_eLpNorm_sq (((hu (φ k)).hasH1Gradient.memLp.sub (hu (φ (k+1))).hasH1Gradient.memLp).restrict _)
    simpa only [Function.comp_apply,ENNReal.toReal_zero,zero_pow two_ne_zero,hE] using hh
  have htB := he.comp hφ.tendsto_atTop
  have htB' : Tendsto (fun k => b (φ (k+1))) atTop (𝓝 e) :=
    htB.comp (tendsto_add_atTop_nat 1)
  have htDiff : Tendsto (fun k => (b (φ k)-b (φ (k+1)))^2 * M) atTop (𝓝 0) := by
    simpa using ((htB.sub htB').pow 2).const_mul M |>.congr (fun k => mul_comm _ _)
  have hfixed : ∀ k, 1 ≤ C*((b (φ k)-b (φ (k+1)))^2*M +
      ∫ y, ‖u (φ k) y-u (φ (k+1)) y‖^2 ∂μ) := by
    intro k
    have h := hExt (b (φ k)) (hb _) ((hu (φ k)).sub (hu (φ (k+1))))
    rw [residual_eigen_difference] at h
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul] at h
    have h' := mul_le_mul_of_nonneg_left (hm (φ (k+1))) (sq_nonneg (b (φ k)-b (φ (k+1))))
    have h'' := hsep (φ k) (φ (k+1)) (hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self _)))
    have hpos : 0 ≤ ∑ i, ∫ y, ‖g (φ k) i y-g (φ (k+1)) i y‖^2 := by positivity
    change 1 ≤ C*((b (φ k)-b (φ (k+1)))^2*M +
      ∫ y in Metric.ball 0 R, ‖u (φ k) y-u (φ (k+1)) y‖^2)
    apply (show 1 ≤ C*((b (φ k)-b (φ (k+1)))^2*(∫ y, ‖u (φ (k+1)) y‖^2) +
      ∫ y in Metric.ball 0 R, ‖u (φ k) y-u (φ (k+1)) y‖^2) by linarith).trans
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  have hl := (htDiff.add t3).const_mul C
  have hn : (1:ℝ) ≤ C*(0+0) := le_of_tendsto_of_tendsto tendsto_const_nhds hl
    (Eventually.of_forall hfixed)
  linarith


lemma IsInLevel.hasH2_of_inverse {mol : Molecule} {c b : ℝ}
    {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 volume}
    (hB : IsShiftedInverse mol c B) {u : R3 → ℂ} (hu : IsInLevel mol b u) :
    ∃ g, HasH2Laplacian u g (fun y => (-2*(mol.potential y+b)) • u y) := by
  rcases hu with rfl | hu
  · refine ⟨0,⟨⟨MemLp.zero,fun i => MemLp.zero,fun η hη i => ?_⟩,?_,fun η hη => ?_⟩⟩
    · simp
    · simpa using (MemLp.zero' : MemLp (fun y : R3 => (0:ℂ)) 2 volume)
    · simp
  · exact hu.hasH2_of_inverse hB

lemma integral_norm_sq_eq_toLp_norm_sq {u : R3 → ℂ} (hu : MemLp u 2 volume) :
    (∫ y, ‖u y‖^2) = ‖hu.toLp u‖^2 := by
  rw [Lp.norm_toLp,toReal_eLpNorm_sq hu]

theorem finite_level_multiplicity (hLC : LocalCompactness) (mol : Molecule) {c b : ℝ} (hb : b < 0)
    {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 volume}
    (hB : IsShiftedInverse mol c B) : FiniteDimensional ℂ (levelFunctions mol b) := by
  let S := levelSubspace mol b
  have hS : FiniteDimensional ℂ S := by
    by_contra hn
    obtain ⟨R,v,hR,hv,hsep⟩ := exists_seq_norm_le_one_le_norm_sub hn
    choose z hz using fun k => (v k).property
    let f : ℕ → R3 → ℂ := fun k => (z k).val
    have hf (k : ℕ) : IsInLevel mol b (f k) := (z k).property
    choose g hg using fun k => (hf k).hasH2_of_inverse hB
    have hm (k : ℕ) : (∫ y, ‖f k y‖^2) ≤ R^2 := by
      rw [integral_norm_sq_eq_toLp_norm_sq (hf k).memLp]
      change ‖levelToLp mol b (z k)‖^2 ≤ R^2
      rw [hz k]
      exact pow_le_pow_left₀ (norm_nonneg _) (hv k) 2
    have hs (i j : ℕ) (hij : i ≠ j) : 1 ≤ ∫ y, ‖f i y-f j y‖^2 := by
      change 1 ≤ ∫ y, ‖(f i-f j) y‖^2
      rw [integral_norm_sq_eq_toLp_norm_sq ((hf i).memLp.sub (hf j).memLp),
        MemLp.toLp_sub (hf i).memLp (hf j).memLp]
      change 1 ≤ ‖levelToLp mol b (z i)-levelToLp mol b (z j)‖^2
      rw [hz i,hz j]
      have hh := hsep hij
      change 1 ≤ ‖(v i).val-(v j).val‖ at hh
      nlinarith [sq_nonneg (‖(v i).val-(v j).val‖-1)]
    exact no_separated_negative_sequence hLC mol hb (fun _ => b) (fun _ => le_rfl)
      tendsto_const_nhds f g hg (sq_nonneg R) hm hs
  letI : FiniteDimensional ℂ (levelToLp mol b).range := hS
  exact FiniteDimensional.of_injective (levelToLp mol b).rangeRestrict
    (fun u v h => levelToLp_injective mol b (congrArg Subtype.val h))

theorem finite_negative_levels (hLC : LocalCompactness) (mol : Molecule) {c b₀ : ℝ} (hc : 0 < c) (hb₀ : b₀ < 0)
    {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 volume}
    (hB : IsShiftedInverse mol c B) :
    {b | b ≤ b₀ ∧ ∃ u, IsBoundState mol b u}.Finite := by
  classical
  by_contra hn
  let S := {b | b ≤ b₀ ∧ ∃ u, IsBoundState mol b u}
  let a := Set.Infinite.natEmbedding S hn
  choose w hw using fun k => (a k).property.2
  let E (k : ℕ) := (a k).val
  have hE : ∀ k, E k ∈ Set.Icc (-c/2) b₀ := fun k =>
    ⟨(hw k).energy_lower hc hB,(a k).property.1⟩
  obtain ⟨e,he,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hE
  let b : ℕ → ℝ := E ∘ φ
  let U (k : ℕ) := (hw (φ k)).memLp.toLp (w (φ k))
  have hU (k : ℕ) : 0 < ‖U k‖ := norm_pos_iff.mpr (hw (φ k)).toLp_ne_zero
  let r (k : ℕ) : ℝ := ‖U k‖⁻¹
  let u (k : ℕ) : R3 → ℂ := fun y => r k • w (φ k) y
  choose g₀ hg₀ using fun k => (hw (φ k)).hasH2_of_inverse hB
  let g (k : ℕ) : Fin 3 → R3 → ℂ := fun i y => r k • g₀ k i y
  have hu (k : ℕ) : HasH2Laplacian (u k) (g k)
      (fun y => (-2*(mol.potential y+b k)) • u k y) := by
    have h := (hg₀ k).const_smul (r k)
    convert h using 1
    funext y
    exact smul_comm _ _ _
  have huLp (k : ℕ) : (hu k).hasH1Gradient.memLp.toLp (u k) = r k • U k :=
    by
      apply Lp.ext
      filter_upwards [(hu k).hasH1Gradient.memLp.coeFn_toLp, Lp.coeFn_smul (r k) (U k),
        (hw (φ k)).memLp.coeFn_toLp] with x hx hy hz
      rw [hx,hy]
      change r k • w (φ k) x = r k • U k x
      rw [hz]
  have hnrm (k : ℕ) : ‖(hu k).hasH1Gradient.memLp.toLp (u k)‖ = 1 := by
    rw [huLp,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hU k))]
    exact inv_mul_cancel₀ (hU k).ne'
  have hnorm (k : ℕ) : (∫ y, ‖u k y‖^2) ≤ 1 := by
    rw [integral_norm_sq_eq_toLp_norm_sq (hu k).hasH1Gradient.memLp,hnrm,one_pow]
  have hsep (i j : ℕ) (hij : i ≠ j) : 1 ≤ ∫ y, ‖u i y-u j y‖^2 := by
    have hbb : b i ≠ b j := fun hh => hij (hφ.injective (a.injective (Subtype.ext hh)))
    have horth : inner ℂ (U i) (U j) = 0 :=
      (hw (φ i)).orthogonal_of_inverse hB (hw (φ j)) hbb
    have horth' : inner ℂ ((hu i).hasH1Gradient.memLp.toLp (u i))
      ((hu j).hasH1Gradient.memLp.toLp (u j)) = 0 := by
      rw [huLp,huLp,RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.real_smul_eq_coe_smul (K := ℂ),
        inner_smul_left,inner_smul_right,horth,mul_zero,mul_zero]
    change 1 ≤ ∫ y, ‖(u i-u j) y‖^2
    rw [integral_norm_sq_eq_toLp_norm_sq ((hu i).hasH1Gradient.memLp.sub (hu j).hasH1Gradient.memLp),
      MemLp.toLp_sub (hu i).hasH1Gradient.memLp (hu j).hasH1Gradient.memLp,norm_sub_sq (𝕜 := ℂ),horth',hnrm,hnrm]
    norm_num
  exact no_separated_negative_sequence hLC mol hb₀ b (fun k => (hE (φ k)).2) hlim
    u g hu zero_le_one hnorm hsep

theorem finite_negative_level_span (hLC : LocalCompactness) (mol : Molecule) {c b : ℝ} (hb : b < 0)
    {B : Lp ℂ 2 (volume : Measure R3) →L[ℂ] Lp ℂ 2 volume}
    (hB : IsShiftedInverse mol c B) :
    ∃ (N : ℕ) (u : Fin N → R3 → ℂ), ∀ w, IsBoundState mol b w →
      ∃ c : Fin N → ℂ, w = fun y => ∑ j, c j * u j y := by
  letI : FiniteDimensional ℂ (levelFunctions mol b) := finite_level_multiplicity hLC mol hb hB
  let e := Module.finBasis ℂ (levelFunctions mol b)
  refine ⟨_,fun j => (e j).val,fun w hw => ?_⟩
  let v : levelFunctions mol b := ⟨w,Or.inr hw⟩
  refine ⟨fun j => e.repr v j,?_⟩
  have hh := congrArg Subtype.val (e.sum_repr v)
  funext y
  simpa only [v,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    using (congrFun hh y).symm

end MolecularGround
