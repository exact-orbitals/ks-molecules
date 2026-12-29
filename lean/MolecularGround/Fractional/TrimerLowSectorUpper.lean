module

public import MolecularGround.Fractional.TrimerLowSectorBounds
public import MolecularGround.Fractional.SlaterCoreEnergy

/-!
# Compact atomic trials for the low trimer sectors

Use the smooth exponential exp(−√(r²+μ³)) cut off on radius R,
with μ = R⁻². Its radial field permits a pointwise upper estimate
for the ground-state transform with no singular limit.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {D R μ C : ℝ} {f θ : R3 → ℝ}

lemma radial_error {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hμ : 0 < μ)
    (hs : t^2 = r^2 + μ^3) :
    (3 - (r*t⁻¹)^2)*t⁻¹ - 2/r + (1 - (r*t⁻¹)^2) ≤ μ := by
  let q := r*t⁻¹
  have hp : 0 < q := by unfold q; positivity
  have hq : q ≤ 1 := by
    rw [show q = r/t by rfl, div_le_one ht]
    nlinarith [show 0 < μ^3 by positivity]
  have he : (3 - q^2)*t⁻¹ - 2/r = -((1-q)^2 * (2+q))/r := by
    unfold q
    field_simp
    ring
  rw [he]
  by_cases h : r ≤ μ
  · rw [neg_div, neg_add_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hr]
    have h1 : 1-q^2 ≤ 2*(1-q) := by nlinarith [sq_nonneg (1-q)]
    nlinarith [mul_le_mul_of_nonneg_right h1 hr.le, mul_le_mul_of_nonneg_right h hr.le,
      sq_nonneg (1-q-r),mul_nonneg (sq_nonneg (1-q)) hp.le]
  have hsmall : 1-q^2 ≤ μ := by
    unfold q
    rw [mul_pow,inv_pow,← div_eq_mul_inv,sub_le_comm,le_div_iff₀ (sq_pos_of_pos ht)]
    nlinarith [show 0 < μ^4 by positivity, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hμ.le (not_le.mp h).le 2) hμ.le]
  exact add_le_of_nonpos_of_le (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) hr.le) hsmall

def profile (μ : ℝ) (x : R3) := Real.exp (-(Real.sqrt (‖x‖^2 + μ^3)))

lemma profile_smooth (hμ : 0 < μ) : ContDiff ℝ ∞ (profile μ) := by
  have hc : ContDiff ℝ ∞ (fun x : R3 => ‖x‖^2) := by
    simpa using contDiff_normSq_sub (ℓ := ContinuousLinearMap.id ℝ R3) (c := 0)
  exact ((hc.add (contDiff_const (c := μ^3))).sqrt (fun _ => by positivity)).neg.exp

lemma profile_deriv (hμ : 0 < μ) (i : Fin 3) (x : R3) :
    partialDeriv i (profile μ) x = -radialField 0 (μ^3) i x * profile μ x := by
  have hd := hasFDerivAt_normSq_comp (ℓ := ContinuousLinearMap.id ℝ R3) (c := 0) (x := x)
    (ψ := fun t => -(Real.sqrt (t + μ^3)))
    ((((hasDerivAt_id _).add_const (μ^3)).sqrt (by simp only [id_eq]; positivity)).neg)
  simp only [ContinuousLinearMap.id_apply,sub_zero] at hd
  unfold profile
  rw [partialDeriv_exp hd.differentiableAt,partialDeriv,hd.fderiv]
  simp [radialField,radialInv,EuclideanSpace.inner_single_right,div_eq_mul_inv]
  ring


def correction (μ : ℝ) (f : R3 → ℝ) (x : R3) :=
  ∑ i, (partialDeriv i (radialField 0 (μ^3) i) x * f x ^ 2 +
    2 * (radialField 0 (μ^3) i x * (partialDeriv i f x * f x)))

lemma correction_zero (hμ : 0 < μ) (hf : IsTest f) :
    Integrable (correction μ f) ∧ (∫ x, correction μ f x) = 0 := by
  let G := radialField 0 (μ^3)
  have hG i : ContDiff ℝ ∞ (G i) := (radial_smooth 0 (by positivity) i).1
  have hdf i : Integrable (fun x => partialDeriv i (G i) x * f x ^ 2) := by
    simpa [Real.norm_eq_abs] using
      hf.integrable_potential ((contDiff_partialDeriv (hG i) i).continuous.locallyIntegrable)
  have hH (i) : Integrable (fun x => G i x * (partialDeriv i f x * f x)) :=
    ((hG i).continuous.mul ((hf.partialDeriv i).smooth.continuous.mul hf.smooth.continuous)).integrable_of_hasCompactSupport (hf.compact.mul_left.mul_left)
  have hi (i) := (hdf i).add ((hH i).const_mul 2)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  unfold correction
  erw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hK : IsCompact (Metric.cthickening 1 (tsupport f)) := hf.compact.isCompact.cthickening
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn (hG i).continuous.continuousOn
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn
    (contDiff_partialDeriv (hG i) i).continuous.continuousOn
  have he := hf.hasH1Gradient.integral_partialDeriv_mul_sq (hG i) i (C := max a b)
    (fun x hx => ⟨(ha x hx).trans (le_max_left _ _), (hb x hx).trans (le_max_right _ _)⟩)
  rw [integral_add' (hdf i) ((hH i).const_mul 2),integral_const_mul]
  simp [Real.norm_eq_abs,mul_comm] at he ⊢
  linarith

lemma radial_sum_error (hμ : 0 < μ) (x : R3) (hx : x ≠ 0) :
    (∑ i, partialDeriv i (radialField 0 (μ^3) i) x) - 2/‖x‖ +
      (1 - ∑ i, radialField 0 (μ^3) i x ^ 2) ≤ μ := by
  let t := Real.sqrt (‖x‖^2 + μ^3)
  have ht : 0 < t := by unfold t; positivity
  have he : (∑ i, radialField 0 (μ^3) i x ^ 2) = (‖x‖ * t⁻¹)^2 := by
    simp [radialField,radialInv,t,mul_pow,← Finset.sum_mul,EuclideanSpace.norm_sq_eq]
  simp_rw [fun i => (radial_smooth 0 (show 0 < μ^3 by positivity) i).2 x,
    ← Finset.sum_mul,Finset.sum_sub_distrib,he]
  simpa [t,radialInv] using radial_error (norm_pos_iff.mpr hx) ht hμ (Real.sq_sqrt (by positivity))

lemma transformed_density (hμ : 0 < μ) (x : R3) (hx : x ≠ 0) :
    2 * localDensity (atomicPotential 0) (1/2) f x + correction μ f x ≤
      (∑ i, (partialDeriv i f x + radialField 0 (μ^3) i x * f x)^2) + μ * (f x)^2 := by
  have he i : (partialDeriv i f x + radialField 0 (μ^3) i x * f x)^2 =
      partialDeriv i f x ^ 2 + 2 * (radialField 0 (μ^3) i x * (partialDeriv i f x * f x)) +
        radialField 0 (μ^3) i x ^ 2 * f x ^ 2 := by ring
  simp only [localDensity,correction,atomicPotential,dist_zero_right,he,Finset.sum_add_distrib,
    ← Finset.sum_mul]
  have hh := mul_le_mul_of_nonneg_right (radial_sum_error hμ x hx) (sq_nonneg (f x))
  linear_combination hh

lemma cutoff_residual (hμ : 0 < μ) {χ : R3 → ℝ} (hχ : IsTest χ)
    (hC : 0 ≤ C) (hgrad : ∀ x, ∑ i, partialDeriv i χ x ^ 2 ≤ C)
    (h1 : ∀ x, ‖x‖ ≤ R/2 → χ x = 1) (h0 : ∀ x, R ≤ ‖x‖ → χ x = 0)
    (hf : f = fun x => χ x * profile μ x) (x : R3) :
    (∑ i, (partialDeriv i f x + radialField 0 (μ^3) i x * f x)^2) ≤
      C * f ((1/2 : ℝ) • x)^2 := by
  have he i : partialDeriv i f x + radialField 0 (μ^3) i x * f x =
      partialDeriv i χ x * profile μ x := by
    rw [hf,partialDeriv_mul (hχ.smooth.differentiable (by simp) x)
      ((profile_smooth hμ).differentiable (by simp) x),profile_deriv hμ]
    ring
  simp_rw [he,mul_pow,← Finset.sum_mul]
  by_cases hx : ‖x‖ ≤ R
  · have hhalf : ‖(1/2 : ℝ) • x‖ ≤ R/2 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num)]; linarith
    simp only [hf,h1 _ hhalf,one_mul]
    refine mul_le_mul (hgrad x) ?_ (sq_nonneg _) hC
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    unfold profile
    refine Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)))
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg x]
  · have hd (i) : partialDeriv i χ x = 0 :=
      partialDeriv_eq_zero_of_notMem (isClosed_le continuous_norm continuous_const)
        (fun y hy => h0 y (le_of_not_ge hy)) i x hx
    simp only [hd,zero_pow two_ne_zero,Finset.sum_const_zero,zero_mul]
    positivity

lemma trial_energy (hμ : 0 < μ) {χ : R3 → ℝ} (hχ : IsTest χ)
    (hC : 0 ≤ C) (hgrad : ∀ x, ∑ i, partialDeriv i χ x ^ 2 ≤ C)
    (h1 : ∀ x, ‖x‖ ≤ R/2 → χ x = 1) (h0 : ∀ x, R ≤ ‖x‖ → χ x = 0)
    (hf : f = fun x => χ x * profile μ x) :
    potentialForm (atomicPotential 0) f ≤ (-1/2 + 4*C + μ/2) * ∫ x, f x ^ 2 := by
  have ht : IsTest f := hf.symm ▸ (show IsTest (fun x => χ x * profile μ x) from
    ⟨hχ.smooth.mul (profile_smooth hμ),hχ.compact.mul_right⟩)
  have hi : Integrable (fun x => f x ^ 2) := by
    simpa [Real.norm_eq_abs] using ht.memLp.integrable_norm_pow two_ne_zero
  have hi' := (integrable_comp_smul_iff volume _ (R := (1/2 : ℝ)) (by norm_num)).mpr hi
  have hd := density_integrable (atomic_locallyIntegrable 0) ht (1/2)
  obtain ⟨hc,hz⟩ := correction_zero hμ ht
  have hle : (∫ x, 2 * localDensity (atomicPotential 0) (1/2) f x + correction μ f x) ≤
      ∫ x, C * f ((1/2 : ℝ) • x)^2 + μ * f x ^ 2 := by
    refine integral_mono_ae ((hd.const_mul 2).add hc) ((hi'.const_mul C).add (hi.const_mul μ)) ?_
    have hn : ∀ᵐ x : R3, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with x hx
    exact (transformed_density hμ x hx).trans (add_le_add
      (cutoff_residual hμ hχ hC hgrad h1 h0 hf x) le_rfl)
  rw [integral_add (hd.const_mul 2) hc, hz, integral_const_mul,
    density_integral (atomic_locallyIntegrable 0) ht, integral_add (hi'.const_mul C) (hi.const_mul μ),
    integral_const_mul, integral_const_mul μ, Measure.integral_comp_smul volume (fun x => f x^2),
    finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hle
  norm_num [Real.norm_eq_abs] at hle
  linarith

lemma form_const (hf : IsTest f) (v : R3 → ℝ) (a : ℝ) :
    potentialForm v (fun x => a * f x) = a^2 * potentialForm v f := by
  have hd i x : partialDeriv i (fun y => a * f y) x = a * partialDeriv i f x := by
    rw [partialDeriv_mul (differentiableAt_const a) (hf.smooth.differentiable (by simp) x)]
    simp [partialDeriv]
  simp only [potentialForm, hd,norm_mul, mul_pow, Real.norm_eq_abs,sq_abs,
    ← Finset.mul_sum, mul_left_comm (v _) (a^2), integral_const_mul]
  ring

theorem compact_atomic_trials :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∃ f : R3 → ℝ, IsTest f ∧
      (∀ x, R ≤ ‖x‖ → f x = 0) ∧ (∫ x, f x ^ 2) = 1 ∧
      potentialForm (atomicPotential 0) f ≤ -1/2 + K/R^2 := by
  obtain ⟨B,hB,ha⟩ := exists_angles
  refine ⟨4*B + 1/2,by positivity,fun R hR => ?_⟩
  obtain ⟨θ,hθ,h0,h1,hg⟩ := ha R hR 0
  let χ : R3 → ℝ := fun x => Real.cos (θ x)
  have hc (x : R3) (hx : R ≤ ‖x‖) : χ x = 0 := by
    simp [χ,h1 x (by simpa using hx)]
  have ho (x : R3) (hx : ‖x‖ ≤ R/2) : χ x = 1 := by
    simp [χ,h0 x (by simpa using hx)]
  have ht : IsTest χ := ⟨Real.contDiff_cos.comp hθ,
    .intro (isCompact_closedBall 0 R) fun x hx => hc x (by
      rw [Metric.mem_closedBall,dist_zero_right] at hx; exact le_of_not_ge hx)⟩
  have hgrad (x) : ∑ i, partialDeriv i χ x ^ 2 ≤ R⁻¹ ^ 2 * B := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hg x)
    rw [show partialDeriv i χ x = _ from partialDeriv_cos hθ i x, mul_pow, neg_sq]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by nlinarith [Real.sin_sq_add_cos_sq (θ x),sq_nonneg (Real.cos (θ x))])
  let u (x : R3) := χ x * profile (R⁻¹ ^ 2) x
  have hu : IsTest u :=
    ⟨ht.smooth.mul (profile_smooth (by positivity)),ht.compact.mul_right⟩
  let m := ∫ x, u x ^ 2
  have hm : 0 < m :=
    (hu.smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      (hu.compact.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
      (fun _ => sq_nonneg _) (by simp [u,ho 0 (by simp; positivity),profile,Real.exp_ne_zero])
  let a := (Real.sqrt m)⁻¹
  have ha2 : a^2 * m = 1 := by
    rw [show a^2 = m⁻¹ by unfold a; rw [inv_pow,Real.sq_sqrt hm.le],inv_mul_cancel₀ hm.ne']
  refine ⟨fun x => a * u x, ⟨contDiff_const.mul hu.smooth,hu.compact.mul_left⟩,
    fun x hx => by simp [u,hc x hx], ?_, ?_⟩
  · simp only [mul_pow,integral_const_mul]
    exact ha2
  rw [form_const hu]
  have h := trial_energy (μ := R⁻¹ ^ 2) (f := u) (by positivity) ht (by positivity)
    hgrad ho hc rfl
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans_eq ?_
  rw [mul_left_comm, ha2]
  ring

variable {K : ℝ} {n : ℕ} {g : EquilateralTrimer D}

structure AtomicTrial (R K : ℝ) where
  u : R3 → ℝ
  test : IsTest u
  vanish : ∀ x, R ≤ ‖x‖ → u x = 0
  normalized : (∫ x, u x ^ 2) = 1
  upper : potentialForm (atomicPotential 0) u ≤ -1/2 + K/R^2

namespace AtomicTrial

variable (T : AtomicTrial R K)

def translate (z x : R3) := T.u (x-z)

lemma translated_test (z : R3) : IsTest (T.translate z) := by
  refine ⟨T.test.smooth.comp (contDiff_id.sub contDiff_const),?_
    ⟩
  refine HasCompactSupport.intro (isCompact_closedBall z R) fun x hx => T.vanish _ ?_
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  exact le_of_not_ge hx

lemma translated_norm (z : R3) : (∫ x, T.translate z x ^ 2) = 1 :=
  (integral_sub_right_eq_self (fun x => T.u x ^ 2) z).trans T.normalized

lemma translated_value (z : R3) :
    potentialForm (atomicPotential z) (T.translate z) = potentialForm (atomicPotential 0) T.u := by
  have hd (i : Fin 3) (x : R3) : partialDeriv i (T.translate z) x = partialDeriv i T.u (x-z) := by
    unfold translate
    simp [partialDeriv,sub_eq_add_neg,fderiv_comp_add_right]
  simp_rw [potentialForm, hd]
  rw [integral_sub_right_eq_self (fun x => ∑ i, ‖partialDeriv i T.u x‖^2) z,
    ← integral_sub_right_eq_self (fun x => atomicPotential 0 x * ‖T.u x‖^2) z]
  simp [atomicPotential,translate,dist_eq_norm]

lemma attraction_on_site (g : EquilateralTrimer D) (hR : 0 < R) (hD : 2*R < D)
    (i : Fin 3) {x : R3} (hx : dist x (g.position i) < R) :
    -g.molecule.potential x ≤ atomicPotential (g.position i) x - 2/(D+R) := by
  have hle : (∑ _j ∈ Finset.univ.erase i, 1/(D+R)) ≤
      ∑ j ∈ Finset.univ.erase i, 1 / dist x (g.position j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hij := g.equilateral i j (Ne.symm (Finset.mem_erase.mp hj).1)
    exact one_div_le_one_div_of_le (by
      linarith [dist_triangle_left (g.position i) (g.position j) x])
      (by linarith [dist_triangle x (g.position i) (g.position j)])
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hle
  norm_num only [show (3-1 : ℕ) = 2 by decide, Nat.cast_ofNat] at hle
  rw [show 2 * (1/(D+R)) = 2/(D+R) by ring] at hle
  change -(∑ j, 1 / dist x (g.position j)) ≤ -(1 / dist x (g.position i)) - 2/(D+R)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  linarith

lemma translated_upper (g : EquilateralTrimer D) (hR : 0 < R) (hD : 2*R < D)
    (i : Fin 3) :
    potentialForm (-g.molecule.potential) (T.translate (g.position i)) ≤
      -1/2 + K/R^2 - 2/(D+R) := by
  let z := g.position i
  let f := T.translate z
  have hf := T.translated_test z
  have h := T.upper
  rw [← T.translated_value z] at h
  refine le_trans ?_ (sub_le_sub h le_rfl)
  unfold potentialForm
  rw [add_sub_assoc]
  refine add_le_add le_rfl ?_
  have hm : (∫ x, ‖f x‖ ^ 2) = 1 := by simpa [Real.norm_eq_abs,f] using T.translated_norm z
  have he : 2/(D+R) = ∫ x, 2/(D+R) * ‖f x‖ ^ 2 := by rw [integral_const_mul,hm,mul_one]
  rw [he, ← integral_sub (hf.integrable_potential (atomic_locallyIntegrable z))
    ((hf.memLp.integrable_norm_pow two_ne_zero).const_mul _)]
  refine integral_mono (hf.integrable_potential (potential_locallyIntegrable g.molecule).neg)
    ((hf.integrable_potential (atomic_locallyIntegrable z)).sub
      ((hf.memLp.integrable_norm_pow two_ne_zero).const_mul _)) fun x => ?_
  change -g.molecule.potential x * ‖f x‖^2 ≤ atomicPotential z x * ‖f x‖^2 - 2/(D+R) * ‖f x‖^2
  rw [← sub_mul]
  by_cases hx : dist x z < R
  · exact mul_le_mul_of_nonneg_right (attraction_on_site g hR hD i hx) (sq_nonneg _)
  have hz : f x = 0 := T.vanish _ (by rwa [← dist_eq_norm,← not_lt])
  simp [hz]

def orbital (g : EquilateralTrimer D) (i : Fin 3) (s : Fin 2) (x : R3) : ℂ :=
  if s = 0 then (T.translate (g.position i) x : ℂ) else 0

lemma orbital_test (g : EquilateralTrimer D) (i : Fin 3) (s : Fin 2) :
    IsTest (T.orbital g i s) := by
  by_cases h : s = 0
  · unfold orbital
    simpa [h,Function.comp_def] using (T.translated_test (g.position i)).clm Complex.ofRealCLM
  · have hz : T.orbital g i s = 0 := funext fun _ => ite_eq_right h
    rw [hz]
    exact ⟨contDiff_const,HasCompactSupport.zero⟩

lemma orbital_support (g : EquilateralTrimer D) (i : Fin 3) (s : Fin 2) {x : R3}
    (h : T.orbital g i s x ≠ 0) : dist x (g.position i) < R := by
  by_contra! he
  rw [dist_eq_norm] at he
  exact h (by simp [orbital,translate,T.vanish _ he])

def determinant (g : EquilateralTrimer D) (hD : 2*R < D) (l : Fin n ↪ Fin 3) :
    SlaterFamily n where
  orbital i := T.orbital g (l i)
  memLp i s := (T.orbital_test g _ s).memLp
  orthonormal i j := by
    rw [Fintype.sum_eq_single (0 : Fin 2)]
    · by_cases hij : i = j
      · subst j
        simp only [orbital,ite_true,RCLike.inner_apply,Complex.conj_ofReal,← pow_two,
          ← Complex.ofReal_pow]
        rw [integral_complex_ofReal,T.translated_norm,Complex.ofReal_one]
      rw [ite_eq_right hij,← integral_zero]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hi : T.orbital g (l i) 0 x = 0
      · simp [hi]
      have hj : T.orbital g (l j) 0 x = 0 := by
        by_contra hj
        linarith [g.equilateral (l i) (l j) (l.injective.ne hij),
          T.orbital_support g _ _ hi,T.orbital_support g _ _ hj,
          dist_triangle_left (g.position (l i)) (g.position (l j)) x]
      simp [hj]
    · intro s hs
      simp [orbital,hs]

lemma determinant_support (g : EquilateralTrimer D) (hD : 2*R < D) (l : Fin n ↪ Fin 3)
    (σ : Spins n) (x : Config n) (hx : (T.determinant g hD l).wave σ x ≠ 0)
    (j k : Fin n) (hjk : j ≠ k) : D-2*R ≤ dist (pos x j) (pos x k) := by
  rw [SlaterFamily.wave_eq_sum] at hx
  obtain ⟨π,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have h (a : Fin n) : dist (pos x a) (g.position (l (π a))) < R := by
    apply T.orbital_support g _ (σ a)
    intro hz
    apply hp
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) hz)
  let i := g.position (l (π j))
  let m := g.position (l (π k))
  have hdist : dist i m = D := g.equilateral _ _ (l.injective.ne (π.injective.ne hjk))
  have h1 : dist (pos x j) i < R := h j
  have h2 : dist (pos x k) m < R := h k
  linarith [dist_triangle_left i m (pos x j),dist_triangle (pos x j) (pos x k) m]

lemma determinant_core (g : EquilateralTrimer D) (hR : 0 < R)
    (hD : 2*R < D) (l : Fin n ↪ Fin 3) :
    noninteractingSectorCore (-g.molecule.potential) 0 (T.determinant g hD l).wave ≤
      n * (-1/2 + K/R^2 - 2/(D+R)) := by
  rw [SlaterFamily.sectorCore _ (fun i s => T.orbital_test g (l i) s)
    (potential_locallyIntegrable _).neg 0]
  simp only [add_zero]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_)
    (show ∑ _ : Fin n, (-1/2 + K/R^2 - 2/(D+R)) ≤ _ by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])
  rw [Fintype.sum_eq_single (0 : Fin 2)]
  · change potentialForm (-g.molecule.potential) (T.orbital g (l i) 0) ≤ _
    rw [show T.orbital g (l i) 0 = fun y => (T.translate (g.position (l i)) y : ℂ)
      from funext fun _ => ite_eq_left rfl, potentialForm_ofReal _ (T.translated_test _)]
    exact T.translated_upper g hR hD (l i)
  intro s hs
  change potentialForm (-g.molecule.potential) (T.orbital g (l i) s) = _
  rw [show T.orbital g (l i) s = 0 from funext fun _ => ite_eq_right hs]
  simp [potentialForm,partialDeriv]

lemma core_to_coulomb {mol : Molecule} {ψ : Spins n → Config n → ℂ} {P : ℝ}
    (ht : IsSectorTest ψ) (hn : sectorNormSq ψ = 1)
    (hp : ∀ σ x, ψ σ x ≠ 0 → (∑ j, ∑ k,
      if j < k then 1 / dist (pos x j) (pos x k) else 0) ≤ P) :
    groundEnergy mol n ≤ ((noninteractingSectorCore (-mol.potential) 0 ψ + P : ℝ) : EReal) := by
  let s := State.of (mol := mol) ψ (fun σ p => partialDeriv p (ψ σ))
    (fun σ => (ht.1 σ).hasH1Gradient) ht.2
  refine le_trans (iInf_le _ (⟨s,hn⟩ : {u : State mol n // u.IsNormalized}))
    (EReal.coe_le_coe_iff.mpr ?_)
  change s.energy ≤ _
  rw [show P = P * ∑ σ, ∫ x, ‖ψ σ x‖ ^ 2 by change P = P * sectorNormSq ψ; rw [hn,mul_one],
    noninteractingSectorCore,Finset.mul_sum,← Finset.sum_add_distrib,State.energy_eq]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hf := (ht.1 σ).hasH1Gradient
  change energyForm mol (ψ σ) (fun p => partialDeriv p (ψ σ)) ≤ _
  rw [hf.energyForm_eq,integral_finsetSum _ (fun p _ => hf.integrable_gradient_sq p),add_assoc]
  refine add_le_add le_rfl ?_
  simp only [Pi.neg_apply,add_zero]
  have ha : Integrable (fun x => (∑ j, -mol.potential (pos x j)) * ‖ψ σ x‖ ^ 2) := by
    simp_rw [Finset.sum_neg_distrib,neg_mul,Finset.sum_mul]
    exact (integrable_finsetSum _ fun j _ => hf.integrable_potential mol j).neg
  rw [← integral_const_mul, ← integral_add ha (hf.integrable_sq.const_mul P)]
  refine integral_mono (hf.integrable_coulomb mol) (ha.add (hf.integrable_sq.const_mul P)) fun x => ?_
  simp only [Molecule.coulombEnergy, Finset.sum_neg_distrib, ← add_mul]
  by_cases h : ψ σ x = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hp σ x h)) (sq_nonneg _)

include T
lemma sector_upper (g : EquilateralTrimer D) (hR : 0 < R)
    (hD : 2*R < D) (l : Fin n ↪ Fin 3) :
    groundEnergy g.molecule n ≤ ((n * (-1/2 + K/R^2 - 2/(D+R)) +
      ∑ j : Fin n, ∑ k : Fin n, if j < k then 1/(D-2*R) else 0 : ℝ) : EReal) := by
  let F := T.determinant g hD l
  refine le_trans (core_to_coulomb (F.isSectorTest (fun i s => T.orbital_test g (l i) s))
    F.normalized ?_) (EReal.coe_le_coe_iff.mpr (add_le_add (T.determinant_core g hR hD l) le_rfl))
  intro σ x hx
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i hjk
    exact one_div_le_one_div_of_le (sub_pos.mpr hD)
      (T.determinant_support g hD l σ x hx j k hjk.ne)
  exact le_rfl

lemma low_trial_upper (g : EquilateralTrimer D) (hR : 0 < R) (hD : 2*R < D) :
    groundEnergy g.molecule 2 ≤
      ((2 * (-1/2 + K/R^2 - 2/(D+R)) + 1/(D-2*R) : ℝ) : EReal) ∧
    groundEnergy g.molecule 3 ≤
      ((3 * (-1/2 + K/R^2 - 2/(D+R)) + 3/(D-2*R) : ℝ) : EReal) := by
  constructor
  · simpa [Fin.sum_univ_two] using T.sector_upper g hR hD (Fin.castLEEmb (by decide : 2 ≤ 3))
  · refine (T.sector_upper g hR hD (Function.Embedding.refl _)).trans_eq ?_
    rw [EReal.coe_eq_coe_iff]
    norm_num [Fin.sum_univ_three]
    ring

end AtomicTrial

/-- A compact trial at one nucleus gives the two remote attractions in the
one-electron upper bound, uniformly over the trimer. -/
theorem one_electron_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ g : EquilateralTrimer D,
      groundEnergy g.molecule 1 ≤ ((-1/2 - 2/D + ε/D : ℝ) : EReal) := by
  obtain ⟨K, hK, trial⟩ := compact_atomic_trials
  let M := 5 + 3/ε
  have hM₄ : 4 < M := by unfold M; linarith [show 0 < 3/ε by positivity]
  have hM : 0 < M := by linarith
  refine ⟨K*M^3, by positivity, fun D hD g => ?_⟩
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  let R := D/M
  have hR : 0 < R := by unfold R; positivity
  have hsep : 2*R < D := by unfold R; field_simp; linarith
  obtain ⟨f, hf, hzero, hnorm, hupper⟩ := trial R hR
  let T : AtomicTrial R K := ⟨f, hf, hzero, hnorm, hupper⟩
  have htrial : groundEnergy g.molecule 1 ≤
      ((-1/2 + K/R^2 - 2/(D+R) : ℝ) : EReal) := by
    simpa [Fin.sum_univ_one] using T.sector_upper g hR hsep (Fin.castLEEmb (by decide : 1 ≤ 3))
  let L := 1/M/D
  have hkin : K/R^2 ≤ L := by unfold R L; field_simp; linarith
  have hremote : 2/D - 2*L ≤ 2/(D+R) := by
    unfold R L
    field_simp
    nlinarith
  have herror : 3*L ≤ ε/D := by
    unfold L
    field_simp
    unfold M
    field_simp
    linarith
  exact htrial.trans (EReal.coe_le_coe_iff.mpr (by linarith))

/-- The upper error is o(1/D) simultaneously in the two occupied counts. -/
theorem low_sector_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ g : EquilateralTrimer D,
      groundEnergy g.molecule 2 ≤ ((-1 - 3/D + ε/D : ℝ) : EReal) ∧
      groundEnergy g.molecule 3 ≤ ((-3/2 - 3/D + ε/D : ℝ) : EReal) := by
  obtain ⟨K,hK,ha⟩ := compact_atomic_trials
  let M := 5 + 21/ε
  have hm : 4 < M := by unfold M; linarith [show 0 < 21/ε by positivity]
  have hM : 0 < M := by linarith
  refine ⟨K*M^3, by positivity, fun D hD g => ?_⟩
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  let R := D/M
  have hR : 0 < R := by unfold R; positivity
  have hs : 2*R < D := by unfold R; field_simp; linarith
  obtain ⟨f,hf,h0,hn,hu⟩ := ha R hR
  let T : AtomicTrial R K := ⟨f,hf,h0,hn,hu⟩
  obtain ⟨h2,h3⟩ := T.low_trial_upper g hR hs
  let L := 1 / M / D
  have hl : 0 < L := by unfold L; positivity
  have h1 : K/R^2 ≤ L := by unfold R L; field_simp; linarith
  have h2' : 2/D - 2*L ≤ 2/(D+R) := by
    unfold R L
    field_simp
    nlinarith
  have h3' : 1/(D-2*R) ≤ 1/D + 4*L := by
    have hp : 0 < D-2*(D/M) := sub_pos.mpr hs
    have hm2 : 0 < M-2 := by linarith
    unfold R L
    field_simp
    nlinarith
  have h4 : 21 * L ≤ ε/D := by
    unfold L
    field_simp
    unfold M
    field_simp
    linarith
  rw [show 2/D = 2*(1/D) by ring] at h2'
  rw [show 3/D = 3*(1/D) by ring]
  constructor
  · refine h2.trans (EReal.coe_le_coe_iff.mpr ?_)
    linarith only [hl,h1,h2',h3',h4]
  · refine h3.trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [show 3/(D-2*R) = 3*(1/(D-2*R)) by ring]
    linarith only [hl,h1,h2',h3',h4]

/-- Both adjacent ionization energies have uniform first-order estimates
with one separation threshold. -/
theorem ionization_energy_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ g : EquilateralTrimer D,
      ∃ E : ℕ → ℝ, (∀ n, (E n : EReal) = groundEnergy g.molecule n) ∧
        |E 1 - E 2 - (1/2 + 1/D)| ≤ ε/D ∧ |E 2 - E 3 - 1/2| ≤ ε/D := by
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨Dl, hDl, lowOne⟩ := one_electron_lower hhalf
  obtain ⟨Du, _, upOne⟩ := one_electron_upper hhalf
  obtain ⟨Dlo, _, lowPair⟩ := low_sector_lower hhalf
  obtain ⟨Dhi, _, upPair⟩ := low_sector_upper hhalf
  let D₀ := max (max Dl Du) (max Dlo Dhi)
  have hl : Dl ≤ D₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hu : Du ≤ D₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hlo : Dlo ≤ D₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hhi : Dhi ≤ D₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D₀, hDl.trans_le hl, fun D hD g => ?_⟩
  obtain ⟨E, hE⟩ := exists_real_integerGroundEnergies g.molecule
  have h₁l := lowOne D (hl.trans hD) g
  have h₁u := upOne D (hu.trans hD) g
  obtain ⟨h₂l, h₃l⟩ := lowPair D (hlo.trans hD) g
  obtain ⟨h₂u, h₃u⟩ := upPair D (hhi.trans hD) g
  rw [← hE 1, EReal.coe_le_coe_iff] at h₁l h₁u
  rw [← hE 2, EReal.coe_le_coe_iff] at h₂l h₂u
  rw [← hE 3, EReal.coe_le_coe_iff] at h₃l h₃u
  have hscale : (ε/2)/D = (ε/D)/2 := by ring
  rw [hscale] at h₁l h₁u h₂l h₂u h₃l h₃u
  rw [show 2/D = 2*(1/D) by ring] at h₁l h₁u
  rw [show 3/D = 3*(1/D) by ring] at h₂l h₂u h₃l h₃u
  exact ⟨E, hE, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem energyBounds_for_ground :
    ∃ R : ℝ, 13 ≤ R ∧ ∃ D₀ : ℝ, 128 * R ≤ D₀ ∧
      ∀ D : ℝ, D₀ ≤ D → ∀ (g : EquilateralTrimer D)
        (neutral : State g.molecule 3) (ion : State g.molecule 2),
        neutral.IsGround → ion.IsGround →
        TrimerEnergyBounds g neutral ion (1/(8*D)) (1/(16*R)) := by
  obtain ⟨R,hR,D₀,hD₀,hb⟩ := energyBounds_of_low_upper
  obtain ⟨D₁,_,hu⟩ := low_sector_upper (ε := 1/8) (by norm_num)
  refine ⟨R,hR,max D₀ D₁,hD₀.trans (le_max_left _ _),fun D hD g neutral ion hn hi => ?_⟩
  obtain ⟨he,hf⟩ := max_le_iff.mp hD
  obtain ⟨h₂,h₃⟩ := hu D hf g
  rw [← hi.2,EReal.coe_le_coe_iff] at h₂
  rw [← hn.2,EReal.coe_le_coe_iff] at h₃
  rw [show 1/8/D = 1/(8*D) by ring] at h₂ h₃
  exact hb D he g neutral ion hn hi h₂ h₃

/-- Exact energy split of a compact determinant. The interaction is the
integral against the actual determinant density, including exchange. -/
theorem determinant_energy_identity (mol : Molecule) (F : SlaterFamily n)
    (ht : ∀ i s, IsTest (F.orbital i s)) :
    (∑ σ, energyForm mol (F.wave σ) (fun p => partialDeriv p (F.wave σ))) =
      (∑ i, ∑ s, potentialForm (-mol.potential) (F.orbital i s)) +
      ∑ σ, ∫ x, (∑ j, ∑ k, if j < k then 1 / dist (pos x j) (pos x k) else 0) *
        ‖F.wave σ x‖ ^ 2 := by
  have he := F.sectorCore ht (potential_locallyIntegrable mol).neg 0
  simp only [add_zero,Pi.neg_apply] at he
  rw [show (∑ i, ∑ s, potentialForm (-mol.potential) (F.orbital i s)) =
      noninteractingSectorCore (-mol.potential) 0 F.wave from he.symm,
    noninteractingSectorCore,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hf := ((F.isSectorTest ht).1 σ).hasH1Gradient
  rw [hf.energyForm_eq, integral_finsetSum _ (fun i _ => hf.integrable_gradient_sq i),add_assoc]
  refine congrArg (fun r : ℝ => (1/2 : ℝ) *
    (∑ q, ∫ x, ‖partialDeriv q (F.wave σ) x‖^2) + r) ?_
  simp only [Pi.neg_apply,add_zero]
  have ha : Integrable (fun x => (∑ j, -mol.potential (pos x j)) * ‖F.wave σ x‖ ^ 2) := by
    simp_rw [Finset.sum_neg_distrib,neg_mul,Finset.sum_mul]
    exact (integrable_finsetSum _ fun j _ => hf.integrable_potential mol j).neg
  rw [add_comm,← sub_eq_iff_eq_add,← integral_sub (hf.integrable_coulomb mol) ha]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [Molecule.coulombEnergy, Finset.sum_neg_distrib]; ring)

end MolecularGround.Fractional.Trimer

namespace MolecularGround.Fractional

/-- The energy estimates needed for exposure hold uniformly for the
selected ground members. Their symmetry and the density obstruction are
the remaining inputs to the uniform trimer conclusion. -/
theorem uniform_trimer_of_selected_ground_members
    (family : ∃ D₀ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧
      ∀ D : ℝ, D₀ < D → ∀ g : EquilateralTrimer D,
        ∃ (neutral : State g.molecule 3) (ion : State g.molecule 2) (ρ₃ ρ₂ : R3 → ℝ),
          g.IsNeutralMember neutral ∧ g.IsIonSinglet ion ∧
          StateHasDensity neutral ρ₃ ∧ StateHasDensity ion ρ₂ ∧
          ∀ t : ℝ, 0 < t → t < t₀ →
            ∀ v : R3 → ℝ, Represents (3-t) v (fun x => (1-t) * ρ₃ x + t * ρ₂ x) →
              ¬ InInfinitesimalClass v) :
    UniformTrimerObstruction := by
  obtain ⟨D₀, t₀, ht₀, ht₁, members⟩ := family
  obtain ⟨R, _, D₁, _, energies⟩ := Trimer.energyBounds_for_ground
  refine uniform_trimer_of_sector_estimates
    ⟨max D₀ D₁, t₀, ht₀, ht₁, fun D hD g => ?_⟩
  obtain ⟨neutral, ion, ρ₃, ρ₂, hn, hi, hd₃, hd₂, hex⟩ :=
    members D ((le_max_left _ _).trans_lt hD) g
  have hD₁ : D₁ ≤ D := (le_max_right _ _).trans hD.le
  exact ⟨neutral, ion, ρ₃, ρ₂, hn, hi, hd₃, hd₂,
    ⟨1/(8*D), 1/(16*R), energies D hD₁ g neutral ion hn.1 hi.1⟩, hex⟩

end MolecularGround.Fractional
