module

public import MolecularGround.Fractional.TrimerLevelBounds

/-! Three-cycle compression of the physical heat evolution in labelled modes. -/

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.LocalizedGap.BlockLabels

open EquilateralTrimer LowSpectrum

variable {D : ℝ} {g : EquilateralTrimer D} {G : LocalizedGap} {H : HeatResolvent g.molecule}
  {hD : 384 * G.R ≤ D} (P : G.BlockLabels g H hD)

def mode (i : Six) : HeatSpace := P.vector i
def coefficient (u : HeatSpace) (i : Six) := ⟪P.mode i,u⟫_ℂ
def projected (u : HeatSpace) := ∑ i, P.coefficient u i • P.mode i
def tail (u : HeatSpace) := u - P.projected u

lemma mode_ortho : Orthonormal ℂ P.mode :=
  P.ortho.comp_linearIsometry (G.block g H).subtypeₗᵢ

lemma tail_orth (u : HeatSpace) : P.tail u ∈ (G.block g H)ᗮ := by
  have ho (i : Six) : ⟪P.mode i,P.tail u⟫_ℂ = 0 := by
    unfold tail projected
    rw [inner_sub_right,inner_sum,Fintype.sum_eq_single i,inner_smul_right,
      orthonormal_iff_ite.mp P.mode_ortho i i,ite_eq_left rfl,mul_one]
    · exact sub_self _
    intro j hj
    rw [inner_smul_right,orthonormal_iff_ite.mp P.mode_ortho i j,ite_eq_right (Ne.symm hj),mul_zero]
  have hs := P.ortho.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [G.block_count g H hD]; simp [Six])
  intro y hy
  let v : G.block g H := ⟨y,hy⟩
  have hm : v ∈ Submodule.span ℂ (Set.range P.vector) := by rw [hs]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun (z : G.block g H) _ => ⟪(z : HeatSpace),P.tail u⟫_ℂ = 0)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨i,rfl⟩; exact ho i
  · exact inner_zero_left _
  · intro a b _ _ ha hb
    rw [Submodule.coe_add,inner_add_left,ha,hb,add_zero]
  · intro a b _ hb
    rw [Submodule.coe_smul_of_tower,inner_smul_left,hb,mul_zero]

lemma tail_norm (u : HeatSpace) : ‖P.tail u‖ ≤ ‖u‖ := by
  have hp : P.projected u ∈ G.block g H := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (P.vector i).property
  have ho := P.tail_orth u _ hp
  have h : ‖u‖^2 = ‖P.projected u‖^2 + ‖P.tail u‖^2 := by
    calc
      _ = ‖P.projected u + P.tail u‖^2 := by rw [tail]; congr 2; abel
      _ = _ := by rw [norm_add_sq (𝕜 := ℂ),ho]; simp
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖P.projected u‖])

def weight (u v : HeatSpace) (i : Six) := (P.coefficient u i * ⟪v,P.mode i⟫_ℂ).re

lemma projected_entry (u v : HeatSpace) (E : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (⟪v,H.evolution E t (P.projected u)⟫_ℂ).re =
      ∑ i, P.weight u v i * Real.exp (-(t*(G.energy g H hD i-E))) := by
  have h : H.evolution E t (P.projected u) =
      ∑ i, P.coefficient u i • H.evolution E t (P.mode i) := by
    unfold projected HeatResolvent.evolution
    rw [map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_comm]
  rw [h,inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right,mode,P.heat_label i E ht,RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_right,mul_left_comm]
  exact (Complex.re_ofReal_mul _ _).trans (mul_comm _ _)

def amplitude (i : Six) := P.weight (G.trialWave g 1) (G.trialWave g Motion.c) i

lemma amplitude_line (hr : G.Radial) (i : Six) (hi : i = none ∨ i = some none) :
    P.amplitude i = ‖⟪G.trialWave g 1,P.mode i⟫_ℂ‖^2 := by
  let S := Motion.cycle g
  have hp : S.pull (P.mode i) = P.mode i := by
    rcases hi with rfl|rfl
    · exact P.ac
    · exact P.tc
  have h : S.pull (G.trialWave g Motion.c) = G.trialWave g 1 := by
    apply Lp.ext
    refine (S.pull_ae _).trans ?_
    filter_upwards [S.mp.quasiMeasurePreserving.ae (G.trialWave_ae g Motion.c),G.trialWave_ae g 1]
      with x hx hy
    have he := Motion.cycle_product g G hr 1 x
    rw [mul_one] at he
    exact hx.trans (he.trans hy.symm)
  unfold amplitude weight coefficient
  rw [← S.pull.inner_map_map (G.trialWave g Motion.c) (P.mode i),hp,h,
    ← inner_conj_symm (P.mode i) (G.trialWave g 1),mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re]

def standard := ∑ j : Fin 4, P.amplitude (some (some j))

lemma entry_expansion (E : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (⟪G.trialWave g Motion.c,H.evolution E t (P.projected (G.trialWave g 1))⟫_ℂ).re =
    P.amplitude (some none) * Real.exp (-(t*(G.energy g H hD (some none)-E))) +
    P.amplitude none * Real.exp (-(t*(G.energy g H hD none-E))) +
    P.standard * Real.exp (-(t*(G.energy g H hD (some (some 0))-E))) := by
  rw [P.projected_entry _ _ E ht,Fintype.sum_option,Fintype.sum_option,standard,Finset.sum_mul]
  unfold amplitude
  have he (j : Fin 4) :
      G.energy g H hD (some (some j)) = G.energy g H hD (some (some 0)) := rfl
  simp_rw [he]
  abel

def trivial := G.energy g H hD (some none)
def alternatingGap := G.energy g H hD none - G.energy g H hD (some none)
def standardGap := G.energy g H hD (some (some 0)) - G.energy g H hD (some none)

def entry (t : ℝ) :=
  (⟪G.trialWave g Motion.c,H.evolution (G.energy g H hD (some none)) t (G.trialWave g 1)⟫_ℂ).re

lemma expansion_error {t : ℝ} (ht : 0 ≤ t) :
    |P.amplitude (some none) + P.amplitude none * Real.exp (-t * alternatingGap (g := g) (H := H) (hD := hD)) +
      P.standard * Real.exp (-t * standardGap (g := g) (H := H) (hD := hD))| ≤
      |entry (g := g) (H := H) (hD := hD) t| + Real.exp (-(t*G.margin)) := by
  let E := G.energy g H hD (some none)
  let u := G.trialWave g 1
  let v := G.trialWave g Motion.c
  let U := H.evolution E t
  have hu : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    ((G.wave_norm g 1).trans (one_pow 2).symm)
  have hv : ‖v‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    ((G.wave_norm g Motion.c).trans (one_pow 2).symm)
  have hx : ‖U (P.tail u)‖ ≤ Real.exp (-(t*G.margin)) := by
    have h := H.evolution_decay E _ G.level (low_kernel _ _ (P.tail_orth u)) ht
    refine (h.trans (mul_le_of_le_one_right (Real.exp_pos _).le ((P.tail_norm u).trans_eq hu))).trans ?_
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by unfold E; linarith [P.uniform_margin (some none)]) ht)
  have he := P.entry_expansion (G.energy g H hD (some none)) ht
  rw [sub_self,mul_zero,neg_zero,Real.exp_zero,mul_one] at he
  unfold alternatingGap standardGap
  rw [neg_mul,neg_mul,← he]
  have hi : U (P.projected u) = U u - U (P.tail u) := by
    unfold U HeatResolvent.evolution tail
    rw [map_sub,smul_sub,sub_sub_cancel]
  change |(⟪v,U (P.projected u)⟫_ℂ).re| ≤ |(⟪v,U u⟫_ℂ).re| + _
  rw [hi,inner_sub_right,Complex.sub_re]
  refine (abs_sub _ _).trans (add_le_add le_rfl ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans ?_)))
  rw [hv,one_mul]
  exact hx

end MolecularGround.Fractional.Trimer.LocalizedGap.BlockLabels
