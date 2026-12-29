module

public import MolecularGround.Fractional.TrimerQuantitativeExposure
public import MolecularGround.Analysis.CosineCutoffs
public import MolecularGround.Analysis.RealTestForms

/-! # One-body localization for the trimer

Separate each nucleus using a cosine and sine partition. The exterior
term costs at most 6/R plus the penalty. On the interior support only
the other two nuclei need a distance estimate.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {R D B s : ℝ} {g : EquilateralTrimer D} {v f θ : R3 → ℝ}

def localDensity (v : R3 → ℝ) (s : ℝ) (f : R3 → ℝ) (x : R3) :=
  1/2 * ∑ a, (partialDeriv a f x)^2 + (v x + s) * (f x)^2

lemma density_integrable (hv : LocallyIntegrable v volume) (hf : IsTest f) (s : ℝ) :
    Integrable (localDensity v s f) := by
  have hi := ((integrable_finsetSum Finset.univ fun a _ =>
    hf.integrable_partialDeriv_sq a).const_mul (1/2 : ℝ)).add
      (hf.integrable_potential (hv.add (locallyIntegrable_const s)))
  unfold localDensity
  simpa [localDensity, Pi.add_def, Real.norm_eq_abs] using hi

lemma density_integral (hv : LocallyIntegrable v volume) (hf : IsTest f) (s : ℝ) :
    (∫ x, localDensity v s f x) = potentialForm v f + s * ∫ x, ‖f x‖ ^ 2 := by
  have hg := integrable_finsetSum Finset.univ fun a _ => hf.integrable_partialDeriv_sq a
  rw [potentialForm, add_assoc, ← integral_const_mul, ← integral_const_mul s,
    ← integral_add' (hf.integrable_potential hv) ((hf.memLp.integrable_norm_pow two_ne_zero).const_mul s),
    ← integral_add (hg.const_mul _) ((hf.integrable_potential hv).add
      ((hf.memLp.integrable_norm_pow two_ne_zero).const_mul s))]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp [localDensity, Real.norm_eq_abs, add_mul])

lemma density_ims (hθ : ContDiff ℝ ∞ θ) (hb : ∀ x, ∑ a, (partialDeriv a θ x)^2 ≤ B)
    (hf : IsTest f) (s : ℝ) (x : R3) :
    localDensity v s (fun y => Real.cos (θ y) * f y) x +
      localDensity v s (fun y => Real.sin (θ y) * f y) x ≤
    localDensity v (s + B/2) f x := by
  have hcos : ContDiff ℝ ∞ (fun x => Real.cos (θ x)) := Real.contDiff_cos.comp hθ
  have hsin : ContDiff ℝ ∞ (fun x => Real.sin (θ x)) := Real.contDiff_sin.comp hθ
  have h1 := mul_le_mul_of_nonneg_right (hb x) (sq_nonneg (f x))
  have h2 (i : Fin 3) :
      partialDeriv i (fun y => Real.cos (θ y) * f y) x ^ 2 +
      partialDeriv i (fun y => Real.sin (θ y) * f y) x ^ 2 =
      partialDeriv i f x ^ 2 + partialDeriv i θ x ^ 2 * f x ^ 2 := by
    rw [partialDeriv_mul (hcos.differentiable (by simp) x) (hf.smooth.differentiable (by simp) x),
      partialDeriv_mul (hsin.differentiable (by simp) x) (hf.smooth.differentiable (by simp) x),
      partialDeriv_cos hθ, partialDeriv_sin hθ]
    linear_combination (partialDeriv i f x ^ 2 + partialDeriv i θ x ^ 2 * f x ^ 2) *
      Real.sin_sq_add_cos_sq (θ x)
  have h3 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 3)) = _) fun i _ => h2 i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at h3
  unfold localDensity
  linear_combination h1 / 2 + h3 / 2 + (v x + s) * f x ^ 2 * Real.sin_sq_add_cos_sq (θ x)

lemma exists_angles : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ z : R3, ∃ θ : R3 → ℝ,
    ContDiff ℝ ∞ θ ∧ (∀ x, dist x z ≤ R/2 → θ x = 0) ∧
    (∀ x, R ≤ dist x z → θ x = Real.pi/2) ∧
    ∀ x, ∑ a, (partialDeriv a θ x)^2 ≤ R⁻¹ ^ 2 * C := by
  let β : ContDiffBump (0 : R3) := ⟨1/2,1,by norm_num,by norm_num⟩
  let α : R3 → ℝ := fun x => Real.pi / 2 * (1 - β x)
  have hα : ContDiff ℝ ∞ α := contDiff_const.mul (contDiff_const.sub β.contDiff)
  have hd : ∀ a x, x ∉ tsupport β → partialDeriv a α x = 0 := fun a x hx => by
    have : partialDeriv a (fun y => α y - Real.pi / 2) x = 0 :=
      partialDeriv_eq_zero_of_notMem (isClosed_tsupport β)
        (fun y hy => by simp [α, image_eq_zero_of_notMem_tsupport hy]) a x hx
    rwa [partialDeriv, fderiv_sub_const] at this
  obtain ⟨C, hC⟩ := (HasCompactSupport.intro (f := fun x => ∑ a, partialDeriv a α x ^ 2)
    β.hasCompactSupport.isCompact fun x hx => by simp [hd _ x hx]).exists_bound_of_continuous
    (continuous_finsetSum _ fun a _ => (contDiff_partialDeriv hα a).continuous.pow 2)
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun R hR z =>
    ⟨fun x => α (R⁻¹ • (x-z)), hα.comp (by fun_prop),
      fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩⟩
  · have h : β (R⁻¹ • (x-z)) = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hR, ← dist_eq_norm]
      change dist x z ≤ R * (1/2)
      linarith)
    simp [α,h]
  · have h : β (R⁻¹ • (x-z)) = 0 := β.zero_of_le_dist (by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        le_inv_mul_iff₀ hR, ← dist_eq_norm]
      change R * 1 ≤ dist x z
      simpa)
    simp [α,h]
  have he (i : Fin 3) : partialDeriv i (fun y => α (R⁻¹ • (y-z))) x =
      R⁻¹ * partialDeriv i α (R⁻¹ • (x-z)) := by
    have h1 := (hα.differentiable (by simp) (R⁻¹ • (x-z))).hasFDerivAt.comp x
      (((hasFDerivAt_id x).sub_const z).const_smul R⁻¹)
    rw [partialDeriv, show fderiv ℝ (fun y => α (R⁻¹ • (y-z))) x = _ from h1.fderiv]
    simp [partialDeriv]
  simp_rw [he, mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC _)) (sq_nonneg _)

lemma density_mono (hv : LocallyIntegrable v volume) (hf : IsTest f)
    {s t : ℝ} (h : s ≤ t) :
    (∫ x, localDensity v s f x) ≤ ∫ x, localDensity v t f x :=
  integral_mono (density_integrable hv hf _) (density_integrable hv hf _)
    fun _ => add_le_add le_rfl (mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _))

lemma localize_sites (hv : LocallyIntegrable v volume) (hB : 0 ≤ B)
    (hθ : ∀ i, ∃ θ : R3 → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ x, dist x (g.position i) ≤ R/2 → θ x = 0) ∧
      (∀ x, R ≤ dist x (g.position i) → θ x = Real.pi/2) ∧
      ∀ x, ∑ a, (partialDeriv a θ x)^2 ≤ B)
    (hnear : ∀ i, ∀ u : R3 → ℝ, IsTest u → (∀ x, R ≤ dist x (g.position i) → u x = 0) →
      0 ≤ ∫ x, localDensity v s u x)
    (hfar : ∀ u : R3 → ℝ, IsTest u → (∀ i x, dist x (g.position i) ≤ R/2 → u x = 0) →
      0 ≤ ∫ x, localDensity v s u x)
    (S : Finset (Fin 3)) (hf : IsTest f)
    (hzero : ∀ i ∉ S, ∀ x, dist x (g.position i) ≤ R/2 → f x = 0) :
    0 ≤ ∫ x, localDensity v (s + S.card * (B/2)) f x := by
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using hfar f hf (fun i => hzero i (by simp))
  | @insert i S hi ih =>
    obtain ⟨θ,hd,h0,h1,hgrad⟩ := hθ i
    let u := fun x => Real.cos (θ x) * f x
    let w := fun x => Real.sin (θ x) * f x
    have hu : IsTest u := ⟨(Real.contDiff_cos.comp hd).mul hf.smooth,hf.compact.mul_left⟩
    have hw : IsTest w := ⟨(Real.contDiff_sin.comp hd).mul hf.smooth,hf.compact.mul_left⟩
    let t := s + S.card * (B/2)
    have hup : 0 ≤ ∫ x, localDensity v t u x :=
      (hnear i u hu (fun x hx => by simp [u,h1 x hx])).trans
        (density_mono hv hu (le_add_of_nonneg_right (by positivity)))
    have hwp : 0 ≤ ∫ x, localDensity v t w x := ih hw (by
      intro j hj x hx
      by_cases h : j = i
      · subst j
        simp [w,h0 x hx]
      simp [w,hzero j (by simp [h,hj]) x hx])
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      show s + (S.card + 1 : ℝ) * (B/2) = t + B/2 by unfold t; ring]
    refine le_trans (add_nonneg hup hwp) ?_
    rw [← integral_add (density_integrable hv hu t) (density_integrable hv hw t)]
    exact integral_mono ((density_integrable hv hu t).add (density_integrable hv hw t))
      (density_integrable hv hf _) (density_ims hd hgrad hf t)

def atomicPotential (z y : R3) := -(1 / dist y z)

lemma atomic_locallyIntegrable (z : R3) : LocallyIntegrable (atomicPotential z) volume := by
  let m : Molecule := ⟨1,fun _ => z,fun _ => 1,fun _ _ _ => Subsingleton.elim _ _,
    fun _ => one_pos⟩
  unfold atomicPotential
  simpa [atomicPotential, m, Molecule.potential, Pi.neg_def] using
    (potential_locallyIntegrable m).neg

def AtomicLower : Prop :=
  ∀ z : R3, ∀ f : R3 → ℝ, IsTest f → 0 ≤ ∫ x, localDensity (atomicPotential z) (1/2) f x

lemma near_nucleus (g : EquilateralTrimer D) (hR : 0 < R) (hD : 2*R ≤ D)
    (i : Fin 3) {x : R3} (hx : dist x (g.position i) < R) :
    atomicPotential (g.position i) x ≤ penalizedPotential g R (1/(2*R)) x + 4/D := by
  have h : x ∉ exterior g R := fun hx' => hx.not_ge (hx' i)
  have hDp : 0 < D := by linarith
  have hle : (∑ j ∈ (Finset.univ.erase i), 1 / dist x (g.position j)) ≤
      ∑ _j ∈ (Finset.univ.erase i), 2 / D := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hdist : D/2 ≤ dist x (g.position j) := by
      have ht := dist_triangle_left (g.position i) (g.position j) x
      rw [g.equilateral i j (Ne.symm (Finset.mem_erase.mp hj).1)] at ht
      linarith
    exact (one_div_le_one_div_of_le (by positivity) hdist).trans_eq (by ring)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hle
  norm_num only [show (3-1 : ℕ) = 2 by decide, Nat.cast_ofNat] at hle
  rw [penalizedPotential, Set.indicator_of_notMem h, sub_zero, atomicPotential]
  change -(1 / dist x (g.position i)) ≤ -(∑ j, 1 / dist x (g.position j)) + 4/D
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [show 2 * (2/D) = 4/D by ring] at hle
  linarith

lemma far_nuclei (g : EquilateralTrimer D) (hR : 13 ≤ R)
    {x : R3} (hx : ∀ i, R/2 < dist x (g.position i)) :
    0 ≤ penalizedPotential g R (1/(2*R)) x + 1/2 := by
  have hp : 0 < R := by linarith
  have hle : (∑ j, 1 / dist x (g.position j)) ≤ ∑ _j : Fin 3, 2 / R := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact (one_div_le_one_div_of_le (by positivity) (hx j).le).trans_eq (by ring)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  push_cast at hle
  have hind : (exterior g R).indicator (fun _ => 1/(2*R)) x ≤ 1/(2*R) := by
    rw [Set.indicator]
    split <;> [exact le_rfl; positivity]
  have hnum : 3 * (2/R) + 1/(2*R) ≤ 1/2 := by field_simp; linarith
  change 0 ≤ -(∑ j, 1 / dist x (g.position j)) -
    (exterior g R).indicator (fun _ => 1/(2*R)) x + 1/2
  linarith

lemma real_penalized_shift (hatom : AtomicLower) (hR : 13 ≤ R) (hD : 2*R ≤ D)
    (hB : 0 ≤ B)
    (hθ : ∀ i, ∃ θ : R3 → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ x, dist x (g.position i) ≤ R/2 → θ x = 0) ∧
      (∀ x, R ≤ dist x (g.position i) → θ x = Real.pi/2) ∧
      ∀ x, ∑ a, (partialDeriv a θ x)^2 ≤ B)
    (hcost : 4/D + 3*(B/2) ≤ 1/(16*R)) :
    ValidFormShift ℝ (penalizedPotential g R (1/(2*R))) (1/2 + 1/(16*R)) := by
  intro f hf
  have hp : 0 < R := by linarith
  have hd : 0 < D := by linarith
  have hv := penalized_locallyIntegrable g R (1/(2*R))
  rw [← density_integral hv hf]
  refine le_trans ?_ (density_mono hv hf (s := 1/2 + 4/D +
      ((Finset.univ : Finset (Fin 3)).card : ℝ) * (B/2)) (by
    rw [Finset.card_univ,Fintype.card_fin]; push_cast; linarith))
  refine localize_sites hv hB hθ ?_ ?_ Finset.univ hf (by simp)
  · intro i u hu hz
    refine (hatom (g.position i) u hu).trans (integral_mono
      (density_integrable (atomic_locallyIntegrable _) hu _) (density_integrable hv hu _) ?_)
    intro x
    by_cases hx : R ≤ dist x (g.position i)
    · simp [localDensity,hz x hx]
    have hc := near_nucleus g hp hD i (lt_of_not_ge hx)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · intro u _ hz
    apply integral_nonneg
    intro x
    apply add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    by_cases hx : ∃ i, dist x (g.position i) ≤ R/2
    · obtain ⟨i,hi⟩ := hx
      simp [hz i x hi]
    push Not at hx
    exact mul_nonneg (by linarith [far_nuclei g hR hx, show 0 < 4/D by positivity]) (sq_nonneg _)

lemma complex_shift (hv : LocallyIntegrable v volume) (hs : ValidFormShift ℝ v s) :
    ValidFormShift ℂ v s := by
  intro f hf
  have hr : IsTest (fun x => (f x).re) := hf.clm Complex.reCLM
  have hi : IsTest (fun x => (f x).im) := hf.clm Complex.imCLM
  have hn : (∫ x, ‖f x‖ ^ 2) = (∫ x, ‖(f x).re‖ ^ 2) + ∫ x, ‖(f x).im‖ ^ 2 := by
    rw [← integral_add (hr.memLp.integrable_norm_pow two_ne_zero)
      (hi.memLp.integrable_norm_pow two_ne_zero)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [norm_sq_eq_re_im, Real.norm_eq_abs])
  rw [potentialForm_re_im v hv hf, hn]
  linarith [hs _ hr,hs _ hi]

/-- The radius is chosen once, independently of D and of the orientation. -/
theorem exists_penalized_shift_of_atomicLower (h : AtomicLower) :
    ∃ R : ℝ, 13 ≤ R ∧ ∀ D : ℝ, 128 * R ≤ D → ∀ g : EquilateralTrimer D,
      ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) (1/2 + 1/(16*R)) := by
  obtain ⟨C,hC,hcut⟩ := exists_angles
  let R := 13 + 48*C
  have hR : 13 ≤ R := by unfold R; linarith
  have hp : 0 < R := by linarith
  refine ⟨R,hR, fun D hD g => complex_shift (penalized_locallyIntegrable _ _ _)
    (real_penalized_shift h hR (by linarith) (by positivity)
      (fun i => hcut R hp (g.position i)) ?_)⟩
  have hd : 0 < D := by linarith
  have h1 : 4/D ≤ 1/(32*R) := by field_simp; linarith
  have h2 : 3*((R⁻¹ ^ 2 * C)/2) ≤ 1/(32*R) := by field_simp; unfold R; linarith
  exact (add_le_add h1 h2).trans_eq (by field_simp; ring)

section Hydrogen

variable {ε : ℝ} (z : R3)

def radialInv (ε : ℝ) (x : R3) := (Real.sqrt (‖x-z‖^2 + ε))⁻¹

def radialField (ε : ℝ) (i : Fin 3) (x : R3) := (x-z) i * radialInv z ε x

lemma radial_smooth (hε : 0 < ε) (i : Fin 3) :
    ContDiff ℝ ∞ (radialField z ε i) ∧
    ∀ x, partialDeriv i (radialField z ε i) x =
      (1 - radialField z ε i x ^ 2) * radialInv z ε x := by
  have hp (x : R3) : 0 < ‖x-z‖^2 + ε := by positivity
  have hn : ContDiff ℝ ∞ (fun x : R3 => ‖x-z‖^2 + ε) :=
    (contDiff_normSq_sub (ℓ := ContinuousLinearMap.id ℝ R3)).add contDiff_const
  have hi : ContDiff ℝ ∞ (radialInv z ε) :=
    (hn.sqrt (fun x => (hp x).ne')).inv (fun x => (Real.sqrt_pos.mpr (hp x)).ne')
  have hc : ContDiff ℝ ∞ fun x : R3 => (x-z) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨hc.mul hi, fun x => ?_⟩
  have hσ : IsRelative (ContinuousLinearMap.id ℝ R3) id := fun _ => rfl
  have h1 : partialDeriv i (fun x : R3 => (x-z) i) x = 1 := hσ.partialDeriv_sub_apply z i x
  have h2 : partialDeriv i (radialInv z ε) x = -(x-z) i * (radialInv z ε x)^3 := by
    have hd := hasFDerivAt_normSq_comp (ℓ := ContinuousLinearMap.id ℝ R3) (c := z) (x := x)
      (ψ := fun t => (Real.sqrt (t + ε))⁻¹)
      ((((hasDerivAt_id _).add_const ε).sqrt (hp x).ne').fun_inv
        (Real.sqrt_pos.mpr (hp x)).ne')
    unfold radialInv
    erw [partialDeriv, hd.fderiv]
    simp [EuclideanSpace.inner_single_right, div_eq_mul_inv]
    ring
  unfold radialField
  rw [partialDeriv_mul (hc.differentiable (by simp) x) (hi.differentiable (by simp) x), h1,h2]
  ring

lemma radial_sq_le (hε : 0 < ε) (x : R3) : ∑ i, radialField z ε i x ^ 2 ≤ 1 := by
  simp only [radialField, mul_pow, ← Finset.sum_mul]
  have hn : ∑ i, (x-z) i ^ 2 = ‖x-z‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  rw [hn, radialInv, inv_pow, Real.sq_sqrt (by positivity), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (by linarith)

lemma radial_div (hε : 0 < ε) (x : R3) :
    2 * radialInv z ε x ≤ ∑ i, partialDeriv i (radialField z ε i) x := by
  simp_rw [fun i => (radial_smooth z hε i).2 x, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith [radial_sq_le z hε x])
    (by unfold radialInv; positivity)

lemma regularized_Coulomb (hε : 0 < ε) (hf : IsTest f) :
    2 * (∫ x, radialInv z ε x * ‖f x‖ ^ 2) ≤
      (∫ x, ∑ i, ‖partialDeriv i f x‖ ^ 2) + ∫ x, ‖f x‖ ^ 2 := by
  let G := radialField z ε
  let H (i : Fin 3) (x : R3) := G i x * ⟪partialDeriv i f x, f x⟫_ℝ
  have hG i : ContDiff ℝ ∞ (G i) := (radial_smooth z hε i).1
  have hdf i : Integrable (fun x => partialDeriv i (G i) x * ‖f x‖^2) :=
    hf.integrable_potential ((contDiff_partialDeriv (hG i) i).continuous.locallyIntegrable)
  have hH (i) : Integrable (H i) := by
    have h1 := (hG i).continuous.mul ((hf.partialDeriv i).smooth.continuous.mul hf.smooth.continuous)
    refine (h1.integrable_of_hasCompactSupport (hf.compact.mul_left.mul_left) :
        Integrable (fun x => G i x * (partialDeriv i f x * f x))).congr ?_
    exact ae_of_all _ fun x => by simp [H,mul_comm]
  have he (i) : (∫ x, partialDeriv i (G i) x * ‖f x‖^2) = -(2 * ∫ x, H i x) := by
    have hK : IsCompact (Metric.cthickening 1 (tsupport f)) := hf.compact.isCompact.cthickening
    obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn (hG i).continuous.continuousOn
    obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn
      (contDiff_partialDeriv (hG i) i).continuous.continuousOn
    exact hf.hasH1Gradient.integral_partialDeriv_mul_sq (hG i) i (C := max a b)
      (fun x hx => ⟨(ha x hx).trans (le_max_left _ _), (hb x hx).trans (le_max_right _ _)⟩)
  have hri : Continuous (radialInv z ε) :=
    ((continuous_id.sub continuous_const).norm.pow 2 |>.add continuous_const).sqrt.inv₀
      (fun x => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)).ne')
  have hr := hf.integrable_potential hri.locallyIntegrable
  have hi := integrable_finsetSum Finset.univ fun i _ => hH i
  have hj := integrable_finsetSum Finset.univ fun i _ => hdf i
  calc
    _ ≤ ∫ x, ∑ i, partialDeriv i (G i) x * ‖f x‖^2 := by
      rw [← integral_const_mul]
      refine integral_mono (hr.const_mul _) hj fun x => ?_
      rw [← mul_assoc, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (radial_div z hε x) (sq_nonneg _)
    _ = ∫ x, -(2 * ∑ i, H i x) := by
      rw [integral_finsetSum _ (fun i _ => hdf i), integral_neg, integral_const_mul,
        integral_finsetSum _ (fun i _ => hH i)]
      simp_rw [he,Finset.sum_neg_distrib,Finset.mul_sum]
    _ ≤ _ := by
      have hk := integrable_finsetSum Finset.univ fun i _ => hf.integrable_partialDeriv_sq i
      rw [← integral_add hk (hf.memLp.integrable_norm_pow two_ne_zero)]
      refine integral_mono (hi.const_mul 2).neg (hk.add (hf.memLp.integrable_norm_pow two_ne_zero))
        fun x => ?_
      have hh (i) : -(2 * H i x) ≤ ‖partialDeriv i f x‖^2 + G i x ^ 2 * ‖f x‖^2 := by
        simp only [H,Real.inner_apply,Real.norm_eq_abs,sq_abs]
        nlinarith [sq_nonneg (partialDeriv i f x + G i x * f x)]
      have hh' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul] at hh'
      exact hh'.trans (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _)
        (radial_sq_le z hε x)))

theorem atomic_lower : AtomicLower := by
  intro z f hf
  let e (k : ℕ) : ℝ := 1/(k+1 : ℝ)
  have he (k) : 0 < e k := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz : ∀ᵐ x : R3, 0 < ‖x-z‖ := by
    have hσ : IsRelative (ContinuousLinearMap.id ℝ R3) id := fun _ => rfl
    exact (hσ.ae_ne z).mono fun x hx => norm_pos_iff.mpr hx
  have hd : Tendsto (fun k => ∫ x, radialInv z (e k) x * ‖f x‖^2) atTop
      (𝓝 (∫ x, -(atomicPotential z x * ‖f x‖^2))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => -(atomicPotential z x * ‖f x‖^2))
      (fun k => ?_) (hf.integrable_potential (atomic_locallyIntegrable z)).neg
      (fun k => ?_) ?_
    · have hr : Continuous (radialInv z (e k)) :=
        ((continuous_id.sub continuous_const).norm.pow 2 |>.add continuous_const).sqrt.inv₀
          (fun x => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (he k))).ne')
      exact (hr.mul (hf.smooth.continuous.norm.pow 2)).aestronglyMeasurable
    · filter_upwards [hz] with x hx
      have hk := he k
      rw [atomicPotential, neg_mul, neg_neg, one_div, dist_eq_norm, radialInv,
        Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right (inv_anti₀ hx ?_) (sq_nonneg _)
      simpa using Real.sqrt_le_sqrt (le_add_of_nonneg_right (he k).le :
        ‖x-z‖^2 ≤ ‖x-z‖^2 + e k)
    · filter_upwards [hz] with x hx
      have hlim : Tendsto (fun k => Real.sqrt (‖x-z‖^2 + e k)) atTop (𝓝 ‖x-z‖) := by
        have hh := (ht.const_add (‖x-z‖^2)).sqrt
        rw [add_zero, Real.sqrt_sq hx.le] at hh
        exact hh
      rw [atomicPotential, neg_mul, neg_neg, one_div, dist_eq_norm]
      exact (hlim.inv₀ hx.ne').mul_const _
  have hh := le_of_tendsto (hd.const_mul 2) (Eventually.of_forall
    fun k => regularized_Coulomb z (he k) hf)
  rw [integral_neg] at hh
  rw [density_integral (atomic_locallyIntegrable z) hf, potentialForm]
  linarith

end Hydrogen

theorem exists_penalized_shift :
    ∃ R : ℝ, 13 ≤ R ∧ ∀ D : ℝ, 128 * R ≤ D → ∀ g : EquilateralTrimer D,
      ValidFormShift ℂ (penalizedPotential g R (1/(2*R))) (1/2 + 1/(16*R)) :=
  exists_penalized_shift_of_atomicLower atomic_lower

theorem uniform_high_sectors :
    ∃ R : ℝ, 13 ≤ R ∧ ∀ D : ℝ, 128 * R ≤ D → ∀ g : EquilateralTrimer D,
      ∀ n : ℕ, 4 ≤ n → ((-(n : ℝ)/2 + 1/(16*R) * n : ℝ) : EReal) ≤
        groundEnergy g.molecule n := by
  obtain ⟨R,hR,h⟩ := exists_penalized_shift
  exact ⟨R,hR,fun D hD g => high_sectors (by linarith) (h D hD g)⟩

end MolecularGround.Fractional.Trimer
