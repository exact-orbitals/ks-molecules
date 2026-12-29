module

public import MolecularGround.Analysis.Pole
public import MolecularGround.Analysis.Products
public import MolecularGround.Fractional.TrimerHeatEvolution

/-! A free Gaussian confined to a moving collision-free tube in the nine
dimensional labelled-electron configuration space. -/

open MeasureTheory Filter Topology
open scoped InnerProductSpace Laplacian ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Tube

abbrev X := Config 3

def profile (t s : ℝ) := Real.exp (-9/2*Real.log t - 151/100*t - s/(2*t))
def free (x : X) (t : ℝ) (y : X) := profile t (‖y-x‖^2)
def window (R s : ℝ) := expNegInvGlue (1-s/R^2)
def cut (R : ℝ) (z y : X) := window R (‖y-z‖^2)
def wave (x : X) (R : ℝ) (z : ℝ → X) (t : ℝ) (y : X) := free x t y * cut R (z t) y

variable (x y z : X) (R t : ℝ)

lemma free_smooth : ContDiff ℝ ∞ (free x t) := by
  unfold free profile
  exact (contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)).exp

lemma cut_smooth : ContDiff ℝ ∞ (cut R z) := by
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _))

lemma wave_test {R : ℝ} (hR : 0 < R) (a : ℝ → X) : IsTest (wave x R a t) := by
  refine ⟨(free_smooth x t).mul (cut_smooth (a t) R),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (a t) R)
  intro w hw
  rw [mem_closedBall_iff_norm]
  by_contra! h
  have hh : 1 - ‖w-a t‖^2/R^2 ≤ 0 := sub_nonpos.mpr
    ((one_le_div (by positivity)).mpr (pow_le_pow_left₀ hR.le h.le 2))
  exact hw (by simp [wave,cut,window,expNegInvGlue.zero_of_nonpos hh])

lemma profile_deriv (s : ℝ) : HasDerivAt (profile t) (profile t s * (-(2*t)⁻¹)) s := by
  exact ((((hasDerivAt_id' s).div_const (2*t)).const_sub
    (-9/2*Real.log t - 151/100*t)).exp).congr_deriv (by simp [profile,mul_comm])

lemma window_deriv (s : ℝ) :
    HasDerivAt (window R) (glue₁ (1-s/R^2) * (-(R^2)⁻¹)) s := by
  exact ((hasDerivAt_glue _).comp s (((hasDerivAt_id' s).div_const (R^2)).const_sub 1)).congr_deriv
    (by simp)

lemma laplace_free :
    Δ (free x t) y = (‖y-x‖^2 * (t⁻¹)^2 - 9*t⁻¹) * free x t y := by
  have he := laplacian_radial (c := x) (fun s _ => profile_deriv t s)
    (fun s _ => (profile_deriv t s).mul_const (-(2*t)⁻¹)) (free_smooth x t) y
  refine he.trans ?_
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,free,mul_inv_rev]
  ring

lemma laplace_cut :
    Δ (cut R z) y =
    4 * ‖y-z‖^2 * glue₂ (1-‖y-z‖^2/R^2) * ((R^2)⁻¹)^2 -
      18 * glue₁ (1-‖y-z‖^2/R^2) * (R^2)⁻¹ := by
  have h (s : ℝ) : HasDerivAt (fun s => glue₁ (1-s/R^2))
      (glue₂ (1-s/R^2) * (-(R^2)⁻¹)) s :=
    ((hasDerivAt_glue₁ _).comp s (((hasDerivAt_id' s).div_const (R^2)).const_sub 1)).congr_deriv
      (by simp)
  have he := laplacian_radial (c := z) (fun s _ => window_deriv R s)
    (fun s _ => (h s).mul_const (-(R^2)⁻¹)) (cut_smooth z R) y
  refine he.trans ?_
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma partial_radial (f : ℝ → ℝ) {d : ℝ} (h : HasDerivAt f d (‖y-x‖^2))
    (i : Fin 3 × Fin 3) :
    partialDeriv i (fun w => f (‖w-x‖^2)) y = d * (2*(y-x) i) := by
  have hd := h.comp_hasFDerivAt y (((hasFDerivAt_id y).sub_const x).norm_sq)
  rw [partialDeriv]
  refine (congrFun (congrArg DFunLike.coe hd.fderiv) _).trans ?_
  simp [EuclideanSpace.inner_single_right]

lemma cross :
    (∑ i, partialDeriv i (free x t) y * partialDeriv i (cut R z) y) =
      2 * free x t y * t⁻¹ * glue₁ (1-‖y-z‖^2/R^2) * (R^2)⁻¹ * ⟪y-x,y-z⟫_ℝ := by
  rw [PiLp.inner_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold free cut
  rw [partial_radial x y _ (profile_deriv t _),partial_radial z y _ (window_deriv R _),
    Real.inner_apply,mul_inv_rev]
  ring

lemma free_time {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => free x s y) (1/2 * Δ (free x t) y - 151/100 * free x t y) t := by
  have h := (((((hasDerivAt_id' t).log ht.ne').const_mul (-9/2)).sub
    ((hasDerivAt_id' t).const_mul (151/100))).sub
    ((hasDerivAt_const t (‖y-x‖^2)).div ((hasDerivAt_id' t).const_mul 2) (by positivity))).exp
  refine h.congr_deriv ?_
  rw [laplace_free]
  unfold free profile
  simp only [Pi.sub_apply,Pi.div_apply]
  ring

lemma cut_time {a : ℝ → X} {v : X} (ha : HasDerivAt a v t) :
    HasDerivAt (fun s => cut R (a s) y)
      (2 * glue₁ (1-‖y-a t‖^2/R^2) * (R^2)⁻¹ * ⟪y-a t,v⟫_ℝ) t := by
  refine ((window_deriv R _).comp t (ha.const_sub y).norm_sq).congr_deriv ?_
  simp only [inner_neg_right]
  ring

private lemma cutoff_bound (w : ℝ) (hw : w ≤ 1) :
    11 * glue₁ w - 2 * (1-w) * glue₂ w ≤ 432 * expNegInvGlue w := by
  rcases le_or_gt w 0 with h|h
  · obtain ⟨h1,h2,h3⟩ := glue_of_nonpos h
    simp [h1,h2,h3]
  unfold glue₁ glue₂
  simp only [← mul_assoc,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (expNegInvGlue.nonneg _)
  by_cases hq : w ≤ 1/4
  · have hi : 4 ≤ w⁻¹ := by rw [le_inv_comm₀ (by norm_num) h]; linarith
    have h1 : 8 ≤ w⁻¹ ^ 2 - 2 * w⁻¹ := by nlinarith
    have h2 := mul_le_mul (show 3/4 ≤ 1-w by linarith) h1 (by norm_num) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg w⁻¹),sq_nonneg w⁻¹]
  · have hi : w⁻¹ ≤ 4 := by rw [inv_le_comm₀ h (by norm_num)]; linarith
    have h1 : w⁻¹ ^ 2 ≤ 16 := by nlinarith [inv_pos.mpr h]
    have h2 : -1 ≤ (1-w)*(w⁻¹ ^ 2 - 2*w⁻¹) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg (w⁻¹-1))]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg w⁻¹),h1]

lemma drift (v : X) (hR : 0 < R) (ht : 0 < t) (hy : ‖y-z‖ ≤ R)
    (hv : ‖v - t⁻¹ • (z-x)‖ ≤ R⁻¹) :
    ⟪y-z,v⟫_ℝ - t⁻¹ * ⟪y-x,y-z⟫_ℝ ≤ 1 := by
  have h := (real_inner_le_norm (y-z) (v - t⁻¹ • (z-x))).trans
    (mul_le_mul hy hv (norm_nonneg _) hR.le)
  rw [inner_sub_right,real_inner_smul_right,mul_inv_cancel₀ hR.ne'] at h
  rw [real_inner_comm (y-z),show y-x = y-z+(z-x) by abel,
    inner_add_right,real_inner_self_eq_norm_sq]
  linarith [mul_nonneg (inv_pos.mpr ht).le (sq_nonneg ‖y-z‖)]

def Clear (y : X) : Prop := ∀ i j, i < j → 1000 ≤ dist (pos y i) (pos y j)

lemma cost (mol : Molecule) (h : Clear y) {E : ℝ} (hE : -301/200 ≤ E) :
    mol.coulombEnergy y - E ≤ 1509/1000 := by
  have hp : 0 ≤ ∑ i, mol.potential (pos y i) := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun j _ => div_nonneg (mol.charge_pos j).le dist_nonneg
  have hq (i j : Fin 3) (hij : i < j) : 1 / dist (pos y i) (pos y j) ≤ 1 / 1000 :=
    one_div_le_one_div_of_le (by norm_num) (h i j hij)
  unfold Molecule.coulombEnergy
  norm_num [Fin.sum_univ_succ] at hp ⊢
  simp only [one_div] at hq
  linarith [hq 0 1 (by decide),hq 0 2 (by decide),hq 1 2 (by decide)]

private lemma residual {p q d V : ℝ} (hp : 1000000 ≤ p) (hq : 0 ≤ q)
    (h : q ≤ p → d ≤ 1 ∧ V ≤ 1509/1000) :
    (2*d+9) * glue₁ (1-q/p) * p⁻¹ - 2*q*glue₂ (1-q/p)*(p⁻¹)^2 +
      (V-151/100) * expNegInvGlue (1-q/p) ≤ 0 := by
  have hpos : 0 < p := by linarith
  rcases le_or_gt q p with hl|hl
  · obtain ⟨hd,hv⟩ := h hl
    let w := 1-q/p
    have hm := expNegInvGlue.nonneg w
    have hh := cutoff_bound w (sub_le_self _ (div_nonneg hq hpos.le))
    have hg : 0 ≤ glue₁ w := mul_nonneg (sq_nonneg _) hm
    rw [show 1-w = q*p⁻¹ by unfold w; ring] at hh
    have ht : 432 * p⁻¹ ≤ 1/1000 := by
      rw [← div_eq_mul_inv,div_le_iff₀ hpos]; linarith
    change (2*d+9)*glue₁ w*p⁻¹ - 2*q*glue₂ w*(p⁻¹)^2 + (V-151/100)*expNegInvGlue w ≤ 0
    linarith only [mul_le_mul_of_nonneg_right hh (inv_pos.mpr hpos).le,
      mul_le_mul_of_nonneg_right ht hm,mul_le_mul_of_nonneg_right hv hm,
      mul_le_mul_of_nonneg_right hd (mul_nonneg hg (inv_pos.mpr hpos).le)]
  · obtain ⟨ha,hb,hc⟩ := glue_of_nonpos (sub_nonpos.mpr ((one_le_div hpos).mpr hl.le))
    simp [ha,hb,hc]

structure Path (x : X) (R T : ℝ) where
  center : ℝ → X
  velocity : ℝ → X
  radius : 1000 ≤ R
  initial : center 0 = x
  deriv : ∀ t ∈ Set.Icc (0:ℝ) T, HasDerivAt center (velocity t) t
  slow : ∀ t ∈ Set.Ioc (0:ℝ) T, ‖velocity t - t⁻¹ • (center t - x)‖ ≤ R⁻¹
  clear : ∀ t ∈ Set.Ioc (0:ℝ) T, ∀ y : X, ‖y-center t‖ ≤ R → Clear y

variable {x R t} {T E : ℝ}

set_option maxHeartbeats 700000 in
theorem subsolution (mol : Molecule) (P : Path x R T) (ht : t ∈ Set.Ioc (0:ℝ) T)
    (hE : -301/200 ≤ E) :
    ∃ d, HasDerivAt (fun s => wave x R P.center s y) d t ∧
      d - 1/2 * Δ (wave x R P.center t) y +
        (mol.coulombEnergy y-E) * wave x R P.center t y ≤ 0 := by
  let z := P.center t
  let v := P.velocity t
  have hr : 0 < R := by linarith [P.radius]
  have he := residual (p := R^2) (q := ‖y-z‖^2)
    (d := ⟪y-z,v⟫_ℝ - t⁻¹ * ⟪y-x,y-z⟫_ℝ) (V := mol.coulombEnergy y-E)
    (by nlinarith [P.radius]) (sq_nonneg _) (fun hy => by
      have h := (sq_le_sq₀ (norm_nonneg _) hr.le).mp hy
      exact ⟨drift x y z R t v hr ht.1 h (P.slow t ht),cost y mol (P.clear t ht y h) hE⟩)
  have hl := laplacian_smul_eq (free_smooth x t) (cut_smooth z R) y
  simp only [smul_eq_mul] at hl
  rw [cross,laplace_cut] at hl
  refine ⟨_,(free_time x y ht.1).mul (cut_time y R t (P.deriv t ⟨ht.1.le,ht.2⟩)),?_⟩
  unfold wave
  rw [hl]
  unfold z v at *
  unfold cut window
  have hm : 0 ≤ free x t y := (Real.exp_pos _).le
  linarith only [mul_nonpos_of_nonneg_of_nonpos hm he]

theorem eventually_terminal :
    ∀ᶠ D : ℝ in atTop, ∀ (x y : X) (R : ℝ) (P : Path x R (4/5*D)),
      ‖y - P.center (4/5*D)‖ ≤ R/2 → ‖y-x‖^2 ≤ 401/200 * D^2 →
      Real.exp (-247/100*D) ≤ wave x R P.center (4/5*D) y := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/1000 by norm_num),
    eventually_ge_atTop (1000:ℝ)] with D h hD x y R P hy hd
  have hpos : 0 < D := by linarith
  have hr : 0 < R := by linarith [P.radius]
  simp only [id,Real.norm_eq_abs,abs_of_pos hpos] at h
  have hlog := (Real.log_le_log (show 0 < 4/5*D by positivity)
    (show 4/5*D ≤ D by linarith)).trans ((le_abs_self _).trans h)
  have hdist : ‖y-x‖^2 / (2*(4/5*D)) ≤ 401/320*D := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  let w := 1 - ‖y-P.center (4/5*D)‖^2/R^2
  have hw : 3/4 ≤ w := by
    have h1 : ‖y-P.center (4/5*D)‖^2/R^2 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [pow_le_pow_left₀ (norm_nonneg _) hy 2]
    unfold w
    linarith
  have hi : w⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  change _ ≤ Real.exp _ * expNegInvGlue w
  rw [expNegInvGlue,ite_eq_right (by linarith : ¬w ≤ 0),← Real.exp_add,Real.exp_le_exp]
  linarith

end MolecularGround.Fractional.Trimer.Tube
