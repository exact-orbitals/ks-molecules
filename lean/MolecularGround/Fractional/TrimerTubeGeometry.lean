module

public import MolecularGround.Fractional.TrimerTubePath
public import MolecularGround.Fractional.TrimerTubeMinorant
public import MolecularGround.Fractional.TrimerStatements

/-! Separation of the three particles along a bent exchange path. -/

open Set Filter MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.Tube

private theorem exchanging_pair_sep {a b : R3} {D M s : ℝ}
    (hab : ‖a‖ = D) (hb : ‖b‖ = M) (h : ⟪a,b⟫_ℝ = 0)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hM : 0 ≤ M) (hD : 2*M ≤ D) :
    M ≤ ‖(1-2*s) • a + (8*s*(1-s)) • b‖ := by
  have hsq : ‖(1-2*s) • a + (8*s*(1-s)) • b‖^2 =
      (1-2*s)^2 * D^2 + (8*s*(1-s))^2 * M^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hab, hb]
    ring
  apply (sq_le_sq₀ hM (norm_nonneg _)).1
  rw [hsq]
  by_cases hc : |1-2*s| ≤ 1/2
  · rw [abs_le] at hc
    have hl : 1/4 ≤ s := by linarith
    have hu : s ≤ 3/4 := by linarith
    have hp : 1 ≤ 8*s*(1-s) := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    have hh : M^2 ≤ (8*s*(1-s))^2 * M^2 := by
      simpa using mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hp 2) (sq_nonneg M)
    exact hh.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  · have hh : M ≤ |1-2*s| * D := by
      calc
        M ≤ (1/2) * D := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hc)) (by linarith)
    have he := pow_le_pow_left₀ hM hh 2
    rw [mul_pow, sq_abs] at he
    exact he.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

private theorem segment_spectator_sep {a b : R3} {D s : ℝ}
    (ha : ‖a‖ = D) (hb : ‖b‖ = D) (hab : ‖a-b‖ = D)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hD : 0 ≤ D) :
    D/2 ≤ ‖(1-s) • a + s • b‖ := by
  have hi : 2 * ⟪a,b⟫_ℝ = D^2 := by
    have h := norm_sub_sq_real a b
    rw [ha, hb, hab] at h
    linarith
  have hsq : ‖(1-s) • a + s • b‖^2 = (1-s+s^2) * D^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha, hb]
    linear_combination (1-s)*s*hi
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).1
  rw [hsq]
  nlinarith [mul_nonneg (sq_nonneg (s-1/2)) (sq_nonneg D)]

private theorem spectator_sep_with_bend {a b e : R3} {D M s : ℝ}
    (ha : ‖a‖ = D) (hb : ‖b‖ = D) (hab : ‖a-b‖ = D) (he : ‖e‖ = M)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    D/2-M ≤ ‖(1-s) • a + s • b + (4*s*(1-s)) • e‖ := by
  have h := segment_spectator_sep ha hb hab hs hs' hD
  have hh : ‖(4*s*(1-s)) • e‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), he]
    exact mul_le_of_le_one_left hM (by nlinarith [sq_nonneg (s-1/2)])
  have ht := norm_sub_le ((1-s) • a + s • b + (4*s*(1-s)) • e) ((4*s*(1-s)) • e)
  rw [add_sub_cancel_right] at ht
  linarith

/-- A configuration specified by three electronic positions. -/
def fromSites (a : Fin 3 → R3) : X :=
  WithLp.toLp 2 fun i => a i.1 i.2

@[simp] theorem pos_fromSites (a : Fin 3 → R3) (i : Fin 3) :
    pos (fromSites a) i = a i := rfl

/-- The displacement is in the direction from the spectator to the midpoint. -/
def exchangeBend {D : ℝ} (g : EquilateralTrimer D) (M : ℝ) : R3 :=
  let a := g.position 0 - g.position 2
  let b := g.position 1 - g.position 2
  (M / ‖a+b‖) • (a+b)

theorem exchangeBend_properties {D : ℝ} (g : EquilateralTrimer D)
    (hD : 0 < D) {M : ℝ} (hM : 0 ≤ M) :
    ‖exchangeBend g M‖ = M ∧
      ⟪g.position 0 - g.position 1, exchangeBend g M⟫_ℝ = 0 := by
  let a := g.position 0 - g.position 2
  let b := g.position 1 - g.position 2
  have ha : ‖a‖ = D := (dist_eq_norm _ _).symm.trans (g.equilateral 0 2 (by decide))
  have hb : ‖b‖ = D := (dist_eq_norm _ _).symm.trans (g.equilateral 1 2 (by decide))
  have hab : ‖a-b‖ = D := by
    rw [show a-b = g.position 0-g.position 1 by dsimp [a,b]; abel, ← dist_eq_norm]
    exact g.equilateral 0 1 (by decide)
  have hsum : ‖a+b‖ ≠ 0 := by
    have h := norm_add_sq_real a b
    have h' := norm_sub_sq_real a b
    rw [ha,hb,hab] at h'
    rw [ha,hb] at h
    intro hz
    rw [hz] at h
    nlinarith
  refine ⟨?_, ?_⟩
  · change ‖(M / ‖a+b‖) • (a+b)‖ = M
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hM (norm_nonneg _)),
      div_mul_cancel₀ _ hsum]
  · change ⟪g.position 0-g.position 1, (M / ‖a+b‖) • (a+b)⟫_ℝ = 0
    rw [show g.position 0-g.position 1 = a-b by dsimp [a,b]; abel, real_inner_smul_right,
      inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm b a, ha, hb]
    ring

def firstTwoBend {D : ℝ} (g : EquilateralTrimer D) (M : ℝ) : X :=
  fromSites ![exchangeBend g M, -exchangeBend g M, 0]

def unswapped {D : ℝ} (g : EquilateralTrimer D) : X := fromSites g.position

def swapped {D : ℝ} (g : EquilateralTrimer D) : X :=
  fromSites ![g.position 1, g.position 0, g.position 2]

theorem swapped_dist_sq {D : ℝ} (g : EquilateralTrimer D) :
    ‖swapped g - unswapped g‖^2 = 2*D^2 := by
  rw [← sum_norm_pos_sq]
  simp only [Fin.sum_univ_three, swapped, unswapped, pos_sub, pos_fromSites]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [← dist_eq_norm, ← dist_eq_norm, g.equilateral 1 0 (by decide),
    g.equilateral 0 1 (by decide)]
  ring

theorem norm_firstTwoBend_le {D : ℝ} (g : EquilateralTrimer D)
    (hD : 0 < D) {M : ℝ} (hM : 0 ≤ M) :
    ‖firstTwoBend g M‖ ≤ 2*M := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [← sum_norm_pos_sq]
  simp only [firstTwoBend, Fin.sum_univ_three, pos_fromSites]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    (exchangeBend_properties g hD hM).1]
  nlinarith

theorem bentCenter_perturb_start (x x' y b : X) {t T r : ℝ} (hT : 0 < T)
    (ht : 0 ≤ t) (ht' : t ≤ T) (hr : 0 ≤ r) (hx : ‖x'-x‖ ≤ r) :
    ‖bentCenter x' y b T t - bentCenter x y b T t‖ ≤ r := by
  have h : bentCenter x' y b T t - bentCenter x y b T t = (1-t/T) • (x'-x) := by
    unfold bentCenter
    module
  rw [h, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one hT).2 ht'))]
  exact (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ((div_le_one hT).2 ht'))).trans
    (mul_le_of_le_one_left hr (by linarith [div_nonneg ht hT.le]))

theorem equilateral_bent_separation {D : ℝ} (g : EquilateralTrimer D)
    (hD : 0 < D) {M t T : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (ht' : t ≤ T)
    (hM : 0 ≤ M) (hDM : 4*M ≤ D) (i j : Fin 3) (hij : i < j) :
    M ≤ dist (pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) i)
      (pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) j) := by
  let a := g.position 0 - g.position 2
  let b := g.position 1 - g.position 2
  let e := exchangeBend g M
  let s := t/T
  have hs : 0 ≤ s := div_nonneg ht hT.le
  have hs' : s ≤ 1 := (div_le_one hT).2 ht'
  have ha : ‖a‖ = D := (dist_eq_norm _ _).symm.trans (g.equilateral 0 2 (by decide))
  have hb : ‖b‖ = D := (dist_eq_norm _ _).symm.trans (g.equilateral 1 2 (by decide))
  have hab : ‖a-b‖ = D := by
    rw [show a-b = g.position 0-g.position 1 by dsimp [a,b]; abel, ← dist_eq_norm]
    exact g.equilateral 0 1 (by decide)
  have hba : ‖b-a‖ = D := (norm_sub_rev b a).trans hab
  obtain ⟨he, hpair⟩ := exchangeBend_properties g hD hM
  have hpair' : ⟪a-b,e⟫_ℝ = 0 := by
    rw [show a-b = g.position 0-g.position 1 by dsimp [a,b]; abel]
    exact hpair
  have hp := exchanging_pair_sep hab he hpair' hs hs' hM (by linarith : 2*M ≤ D)
  have h02 := spectator_sep_with_bend ha hb hab he hs hs' hM hD.le
  have h12 := spectator_sep_with_bend hb ha hba (by simpa only [norm_neg] using he
    : ‖-e‖ = M) hs hs' hM hD.le
  have hc0 : pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) 0 =
      g.position 0 + s • (g.position 1 - g.position 0) + (4*s*(1-s)) • e := rfl
  have hc1 : pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) 1 =
      g.position 1 + s • (g.position 0 - g.position 1) + (4*s*(1-s)) • (-e) := rfl
  have hc2 : pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) 2 =
      g.position 2 := by
    change g.position 2 + s • (g.position 2 - g.position 2) + (4*s*(1-s)) • (0:R3) = _
    simp
  fin_cases i <;> fin_cases j <;> norm_num at hij

  · change M ≤ dist (pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) 0)
      (pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) 1)
    rw [dist_eq_norm, hc0, hc1, show
      g.position 0 + s • (g.position 1 - g.position 0) + (4*s*(1-s)) • e -
        (g.position 1+s • (g.position 0-g.position 1)+(4*s*(1-s)) • (-e)) =
          (1-2*s) • (a-b) + (8*s*(1-s)) • e by dsimp [a,b]; module]
    exact hp
  · change M ≤ dist (pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) 0)
      (pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) 2)
    rw [dist_eq_norm, hc0, hc2, show
      g.position 0 + s • (g.position 1 - g.position 0) + (4*s*(1-s)) • e - g.position 2 =
        (1-s) • a + s • b + (4*s*(1-s)) • e by dsimp [a,b]; module]
    exact (by linarith : M ≤ D/2-M).trans h02
  · change M ≤ dist (pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) 1)
      (pos (bentCenter (unswapped g) (swapped g) (firstTwoBend g M) T t) 2)
    rw [dist_eq_norm, hc1, hc2, show
      g.position 1 + s • (g.position 0 - g.position 1) + (4*s*(1-s)) • (-e) - g.position 2 =
        (1-s) • b + s • a + (4*s*(1-s)) • (-e) by dsimp [a,b]; module]
    exact (by linarith : M ≤ D/2-M).trans h12

theorem eventually_equilateral_bentPath (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (x : X),
      ‖x - unswapped g‖ ≤ r → ∃ R : ℝ, ∃ P : Path x R (4/5*D), Smooth P ∧
      ∀ y : X, ‖y - swapped g‖ ≤ r →
        ‖y - P.center (4/5*D)‖ ≤ R/2 ∧ ‖y-x‖^2 ≤ 401/200*D^2 := by
  let R : ℝ := 1000 + 2*r
  let M : ℝ := 1000 + 2*R + 2*r
  have hR : 1000 ≤ R := by dsimp [R]; linarith
  have hR0 : 0 < R := by linarith
  have hM : 0 ≤ M := by dsimp [M]; linarith
  filter_upwards [eventually_ge_atTop (max 1 (max (4*M) (max (10*M*R) (10000*r))))] with
    D hD g x hx
  have hD0 : 0 < D := by linarith [le_max_left (1:ℝ) (max (4*M) (max (10*M*R) (10000*r)))]
  have hbounds := (le_max_right (1:ℝ) _).trans hD
  have hDM : 4*M ≤ D := (le_max_left _ _).trans hbounds
  have hMR : 10*M*R ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans hbounds)
  have hDr : 10000*r ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans hbounds)
  let T := (4/5:ℝ)*D
  have hT : 0 < T := by dsimp [T]; positivity
  let b := firstTwoBend g M
  have hslow : 4*‖b‖/T ≤ R⁻¹ := by
    apply (div_le_iff₀ hT).2
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hR0).2
    have hnorm : ‖b‖ ≤ 2*M := norm_firstTwoBend_le g hD0 hM
    dsimp [T]
    nlinarith [mul_le_mul_of_nonneg_right hnorm hR0.le]
  have hclear (t : ℝ) (ht : t ∈ Ioc 0 T) (i j : Fin 3) (hij : i < j) :
      1000 + 2*R ≤ dist (pos (bentCenter x (swapped g) b T t) i)
        (pos (bentCenter x (swapped g) b T t) j) := by
    let z := bentCenter (unswapped g) (swapped g) b T t
    let w := bentCenter x (swapped g) b T t
    have hzw : ‖w-z‖ ≤ r := bentCenter_perturb_start _ _ _ _ hT ht.1.le ht.2 hr hx
    have hi : dist (pos z i) (pos w i) ≤ r := by
      rw [dist_comm, dist_eq_norm, ← pos_sub]
      exact (norm_pos_le _ _).trans hzw
    have hj : dist (pos w j) (pos z j) ≤ r := by
      rw [dist_eq_norm, ← pos_sub]
      exact (norm_pos_le _ _).trans hzw
    have hm : M ≤ dist (pos z i) (pos z j) :=
      equilateral_bent_separation g hD0 hT ht.1.le ht.2 hM hDM i j hij
    change _ ≤ dist (pos w i) (pos w j)
    dsimp [M] at hm
    linarith [dist_triangle (pos z i) (pos w i) (pos z j),
      dist_triangle (pos w i) (pos w j) (pos z j)]
  let P := bentPath x (swapped g) b hT hR hslow hclear
  refine ⟨R, P, bentPath_smooth _ _ _ hT hR hslow hclear, ?_⟩
  intro y hy
  refine ⟨?_, ?_⟩
  · change ‖y-bentCenter x (swapped g) b T T‖ ≤ R/2
    rw [bentCenter_finish _ _ _ hT]
    dsimp [R]
    linarith
  · have hcenter : ‖swapped g - unswapped g‖ ≤ (14143/10000)*D := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
      rw [swapped_dist_sq]
      nlinarith [sq_nonneg D]
    have hdist : ‖y-x‖ ≤ (14143/10000)*D + 2*r := by
      have h1 := norm_sub_le y (swapped g)
      have h2 := norm_sub_le (swapped g) (unswapped g)
      have h3 := norm_sub_le (y-swapped g) (x-swapped g)
      rw [show y-swapped g-(x-swapped g)=y-x by abel, norm_sub_rev x (swapped g)] at h3
      have h4 := dist_triangle (swapped g) (unswapped g) x
      simp only [dist_eq_norm] at h4
      rw [norm_sub_rev (unswapped g) x] at h4
      linarith
    have hnorm : ‖y-x‖ ≤ (14145/10000)*D := by linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by nlinarith [sq_nonneg D])

theorem clear_permute (π : Equiv.Perm (Fin 3)) {x : X} (hx : Clear x) :
    Clear (permute π x) := by
  intro i j hij
  rw [pos_permute, pos_permute]
  rcases lt_or_gt_of_ne (fun h => hij.ne (π.injective h)) with h | h
  · exact hx _ _ h
  · rw [dist_comm]
    exact hx _ _ h

def Path.permuted {x x' : X} {R T : ℝ} (P : Path x R T) (π : Equiv.Perm (Fin 3))
    (h : permuteL π x = x') : Path x' R T where
  center := fun t => permuteL π (P.center t)
  velocity := fun t => permuteL π (P.velocity t)
  radius := P.radius
  initial := (congrArg (permuteL π) P.initial).trans h
  deriv := fun t ht => (permuteL π).toContinuousLinearEquiv.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t (P.deriv t ht)
  slow := fun t ht => by
    rw [← h, ← map_sub, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
    exact P.slow t ht
  clear := fun t ht y hy => by
    let z := (permuteL π).symm y
    have he : permuteL π z = y := (permuteL π).apply_symm_apply y
    have hd : ‖z - P.center t‖ ≤ R := by
      rw [← (permuteL π).norm_map, map_sub, he]
      exact hy
    have hz := clear_permute π (P.clear t ht z hd)
    rwa [← permuteL_apply, he] at hz

theorem Smooth.permuted {x x' : X} {R T : ℝ} {P : Path x R T}
    (hP : Smooth P) (π : Equiv.Perm (Fin 3)) (h : permuteL π x = x') :
    Smooth (P.permuted π h) :=
  ⟨(permuteL π).continuous.comp hP.vel,
    fun t => (permuteL π).toContinuousLinearEquiv.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t (hP.regular t)⟩

private theorem permuteL_inverse (π : Equiv.Perm (Fin 3)) (x : X) :
    permuteL π.symm (permuteL π x) = x := by
  rw [permuteL_apply, permuteL_apply]
  ext ⟨i,k⟩
  change x (π (π.symm i), k) = x (i,k)
  rw [Equiv.apply_symm_apply]

theorem eventually_swapTwelve_path (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (x : X),
      ‖x - unswapped g‖ ≤ r → ∃ R : ℝ, ∃ P : Path x R (4/5*D), Smooth P ∧
      ∀ y : X, ‖y - permuteL (Equiv.swap 1 2) (unswapped g)‖ ≤ r →
        ‖y - P.center (4/5*D)‖ ≤ R/2 ∧ ‖y-x‖^2 ≤ 401/200*D^2 := by
  filter_upwards [eventually_equilateral_bentPath r hr] with D hD g x hx
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let g' : EquilateralTrimer D :=
    ⟨fun i => g.position (π i), g.injective.comp π.injective,
      fun i j hij => g.equilateral (π i) (π j) (fun h => hij (π.injective h))⟩
  have hsame : unswapped g' = permuteL π (unswapped g) := by
    rw [permuteL_apply]
    rfl
  have hswap : swapped g' = permuteL π (permuteL (Equiv.swap 1 2) (unswapped g)) := by
    rw [permuteL_apply, permuteL_apply]
    ext ⟨i,k⟩
    fin_cases i <;> rfl
  have hx' : ‖permuteL π x - unswapped g'‖ ≤ r := by
    rw [hsame, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hx
  obtain ⟨R,P,hP,hend⟩ := hD g' (permuteL π x) hx'
  let P' := P.permuted π.symm (permuteL_inverse π x)
  refine ⟨R,P',hP.permuted π.symm (permuteL_inverse π x),?_⟩
  intro y hy
  have hy' : ‖permuteL π y - swapped g'‖ ≤ r := by
    rw [hswap, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hy
  obtain ⟨h₁,h₂⟩ := hend (permuteL π y) hy'
  refine ⟨?_,?_⟩
  · change ‖y - permuteL π.symm (P.center (4/5*D))‖ ≤ R/2
    rw [← permuteL_inverse π y, ← map_sub, LinearIsometryEquiv.norm_map]
    exact h₁
  · rwa [← map_sub, LinearIsometryEquiv.norm_map] at h₂

theorem eventually_transferPaths (r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D) (q q' : HeatSpace),
      (∀ᵐ y, q y ≠ 0 → ‖y - unswapped g‖ ≤ r) →
      (∀ᵐ x, q' x ≠ 0 → ‖x - permuteL (Equiv.swap 1 2) (unswapped g)‖ ≤ r) →
      TransferPaths D q q' := by
  filter_upwards [eventually_swapTwelve_path r hr] with D hD g q q' hq hq'
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ : σ.symm = σ := Equiv.symm_swap _ _
  have hinv (u : X) : permuteL σ (permuteL σ u) = u := by
    simpa only [hσ] using permuteL_inverse σ u
  filter_upwards [hq'] with x hx hx₀
  have hx' : ‖permuteL σ x - unswapped g‖ ≤ r := by
    have h := hx hx₀
    change ‖x - permuteL σ (unswapped g)‖ ≤ r at h
    rwa [← (permuteL σ).norm_map, map_sub, hinv] at h
  obtain ⟨R,P,hP,hend⟩ := hD g (permuteL σ x) hx'
  refine ⟨R,P.permuted σ (hinv x),hP.permuted σ (hinv x),?_⟩
  filter_upwards [hq] with y hy hy₀
  have hy' : ‖permuteL σ y - permuteL σ (unswapped g)‖ ≤ r := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hy hy₀
  obtain ⟨h₁,h₂⟩ := hend (permuteL σ y) hy'
  refine ⟨?_,?_⟩
  · change ‖y - permuteL σ (P.center (4/5*D))‖ ≤ R/2
    rw [← hinv y, ← map_sub, LinearIsometryEquiv.norm_map]
    exact h₁
  · rwa [← map_sub, LinearIsometryEquiv.norm_map] at h₂

end MolecularGround.Fractional.Trimer.Tube
