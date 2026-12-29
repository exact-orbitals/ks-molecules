module

public import MolecularGround.Fractional.TrimerTubeDerivative

/-! Quadratic paths for the collision-free transfer estimate. -/

open Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Tube

/-- The affine segment with a transverse displacement of peak height `b`. -/
def bentCenter (x y b : X) (T t : ℝ) : X :=
  x + (t / T) • (y - x) + (4 * (t / T) * (1 - t / T)) • b

def bentVelocity (x y b : X) (T t : ℝ) : X :=
  T⁻¹ • (y - x) + (4 * (1 - 2 * (t / T)) / T) • b

theorem bentCenter_deriv (x y b : X) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    HasDerivAt (bentCenter x y b T) (bentVelocity x y b T t) t := by
  have h := (hasDerivAt_id t).div_const T
  have k := (h.const_mul 4).mul (h.const_sub 1)
  apply (((h.smul_const (y-x)).const_add x).add (k.smul_const b)).congr_deriv
  unfold bentVelocity
  simp only [id_eq, one_div, add_right_inj]
  congr 1
  field_simp [hT.ne']
  ring

theorem bentCenter_smooth (x y b : X) (T : ℝ) :
    ContDiff ℝ ∞ (bentCenter x y b T) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => t / T) := contDiff_id.div_const T
  exact (contDiff_const.add (h.smul contDiff_const)).add
    (((contDiff_const.mul h).mul (contDiff_const.sub h)).smul contDiff_const)

@[simp] theorem bentCenter_start (x y b : X) (T : ℝ) :
    bentCenter x y b T 0 = x := by simp [bentCenter]

@[simp] theorem bentCenter_finish (x y b : X) {T : ℝ} (hT : 0 < T) :
    bentCenter x y b T T = y := by simp [bentCenter, hT.ne']

theorem bentCenter_slow (x y b : X) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ioc 0 T) :
    ‖bentVelocity x y b T t - t⁻¹ • (bentCenter x y b T t - x)‖ ≤ 4 * ‖b‖ / T := by
  have hid : bentVelocity x y b T t - t⁻¹ • (bentCenter x y b T t - x) =
      (-4 * t / T^2) • b := by
    unfold bentVelocity bentCenter
    match_scalars
    all_goals try simp [mul_assoc]
    all_goals field_simp [hT.ne', ht.1.ne']; ring
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1] : -4 * t ≤ 0) (sq_nonneg T))]
  calc
    _ ≤ (4 / T) * ‖b‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (le_div_iff₀ hT).2
      field_simp [hT.ne']
      nlinarith [mul_nonneg hT.le (sub_nonneg.mpr ht.2)]
    _ = _ := by ring

theorem clear_of_center (z w : X) {R : ℝ} (hw : ‖w-z‖ ≤ R)
    (hz : ∀ i j : Fin 3, i < j → 1000 + 2 * R ≤ dist (pos z i) (pos z j)) :
    Clear w := by
  intro i j hij
  have hi : dist (pos z i) (pos w i) ≤ R := by
    rw [dist_comm, dist_eq_norm, ← pos_sub]
    exact (norm_pos_le _ _).trans hw
  have hj : dist (pos w j) (pos z j) ≤ R := by
    rw [dist_eq_norm, ← pos_sub]
    exact (norm_pos_le _ _).trans hw
  linarith [hz i j hij, dist_triangle (pos z i) (pos w i) (pos z j),
    dist_triangle (pos w i) (pos w j) (pos z j)]

def bentPath (x y b : X) {T R : ℝ} (hT : 0 < T) (hR : 1000 ≤ R)
    (hslow : 4 * ‖b‖ / T ≤ R⁻¹)
    (hclear : ∀ t ∈ Ioc 0 T, ∀ i j : Fin 3, i < j →
      1000 + 2 * R ≤ dist (pos (bentCenter x y b T t) i) (pos (bentCenter x y b T t) j)) :
    Path x R T where
  center := bentCenter x y b T
  velocity := bentVelocity x y b T
  radius := hR
  initial := bentCenter_start x y b T
  deriv := fun t _ => bentCenter_deriv x y b hT t
  slow := fun _ ht => (bentCenter_slow x y b hT ht).trans hslow
  clear := fun t ht w hw => clear_of_center _ w hw (hclear t ht)

theorem bentPath_smooth (x y b : X) {T R : ℝ} (hT : 0 < T) (hR : 1000 ≤ R)
    (hslow : 4 * ‖b‖ / T ≤ R⁻¹)
    (hclear : ∀ t ∈ Ioc 0 T, ∀ i j : Fin 3, i < j →
      1000 + 2 * R ≤ dist (pos (bentCenter x y b T t) i) (pos (bentCenter x y b T t) j)) :
    Smooth (bentPath x y b hT hR hslow hclear) := by
  refine ⟨?_, bentCenter_deriv x y b hT⟩
  change Continuous (bentVelocity x y b T)
  exact continuous_const.add
    (((continuous_const.mul (continuous_const.sub
      (continuous_const.mul (continuous_id.div_const T)))).div_const T).smul continuous_const)

end MolecularGround.Fractional.Trimer.Tube
