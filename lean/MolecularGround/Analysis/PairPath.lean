module

public import MolecularGround.Analysis.PairAdmissibleAlgebra

/-!
# The physical coefficient at fixed logs

An admissible function `f` stands for the coefficient `u ^ κ • f`, with `u = 1 - D t / d`. Here the
coefficient is a function `pairPath D d f s l` of the two variables `b = (X, U)`: the ratio is
`s ‖U‖ / ‖X‖` and the outer log is `l + log ‖X‖`. Its derivative in a direction `v` is the
coefficient of the admissible function `pairDirectional D d f v`. For fixed `l` it is a Laurent
section at `s = 0`.
-/

open Filter Topology Set
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {m : ℕ} {D d : ℝ} {V : Set (Config m × Config 1)}
  {f : (Config m × Config 1) × ℝ → ℝ → ℂ} {q : ℤ}

/-- The coefficient `u ^ κ • f` at the ratio `s ‖U‖ / ‖X‖` and the outer log `l + log ‖X‖`. -/
def pairPath (D d : ℝ) (f : (Config m × Config 1) × ℝ → ℝ → ℂ) (s l : ℝ)
    (b : Config m × Config 1) : ℂ :=
  let r := s * (‖b.2‖ / ‖b.1‖)
  Real.exp (pairPhaseResidue D d b * Real.log (1 - D * r / d)) •
    f (b, r) (l + Real.log ‖b.1‖ + Real.log (1 - D * r / d))

/-- The derivative of `pairPath D d f s l` in the direction `v` is the coefficient of this
function. -/
def pairDirectional (D d : ℝ) (f : (Config m × Config 1) × ℝ → ℝ → ℂ) (v : Config m × Config 1)
    (p : (Config m × Config 1) × ℝ) (τ : ℝ) : ℂ :=
  let x := fderiv ℝ (fun b : Config m × Config 1 => Real.log ‖b.1‖) p.1 v
  let u := fderiv ℝ (fun b : Config m × Config 1 => Real.log ‖b.2‖) p.1 v
  pairReducedAngular D d f v p τ + (u - x) • pairReducedRatio D d f p τ +
    (x - (u - x) * ((1 - p.2 / (d / D))⁻¹ - 1)) • deriv (f p) τ

lemma contDiffOn_log_norm_fst (hV : V ⊆ pairNonparallel m) :
    ContDiffOn ℝ ∞ (fun b : Config m × Config 1 => Real.log ‖b.1‖) V :=
  isOpenCone_compl_zero.contDiffOn_log_norm.comp contDiff_fst.contDiffOn fun _ hb => (hV hb).1

lemma contDiffOn_log_norm_snd (hV : V ⊆ pairNonparallel m) :
    ContDiffOn ℝ ∞ (fun b : Config m × Config 1 => Real.log ‖b.2‖) V :=
  isOpenCone_compl_zero.contDiffOn_log_norm.comp contDiff_snd.contDiffOn fun _ hb => (hV hb).2.1

/-- The class is closed under derivatives of the coefficient. -/
theorem IsPairAdmissiblePolynomial.directional (hf : IsPairAdmissiblePolynomial V (d / D) f q)
    (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m) (hD : 0 < D) (hd : 0 < d)
    (v : Config m × Config 1) :
    IsPairAdmissiblePolynomial V (d / D) (pairDirectional D d f v) q := by
  have hT : 0 < d / D := div_pos hd hD
  have hx := ((contDiffOn_log_norm_fst hV').fderiv_of_isOpen hV (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := v))
  have hu := ((contDiffOn_log_norm_snd hV').fderiv_of_isOpen hV (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := v))
  have h1 := (of_ratio (.of_contDiffOn hV hT (hu.sub hx))).smul (hf.reducedRatio hV hV' hD hd)
  have h2 := IsPairAdmissibleRatio.of_contDiffOn hV hT (hx.sub (hu.sub hx).neg)
  have h3 := (IsPairAdmissibleRatio.of_contDiffOn hV hT (hu.sub hx).neg).smul (.inv_one_sub hT)
  rw [add_zero] at h3
  have h4 := (of_ratio (h2.add h3)).smul (hf.deriv_tau)
  rw [zero_add] at h1 h4
  refine (((hf.reducedAngular hV hV' hD hd v).add h1).add h4).congr fun a _ t _ τ => ?_
  simp only [pairDirectional, smul_eq_mul]
  congr 2
  ring

/-- In the angles, the ratio and `τ` together, an admissible function is smooth, and its derivative
is the sum of the three derivatives. -/
lemma IsPairAdmissiblePolynomial.contDiffAt_uncurry {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Set E} {T : ℝ} {f : E × ℝ → ℝ → ℂ}
    (hf : IsPairAdmissiblePolynomial V T f q) (hV : IsOpen V) {a : E} (ha : a ∈ V) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (τ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : (E × ℝ) × ℝ => f p.1 p.2) ((a, t), τ) ∧
      ∀ v t' τ', fderiv ℝ (fun p : (E × ℝ) × ℝ => f p.1 p.2) ((a, t), τ) ((v, t'), τ') =
        fderiv ℝ (fun b => f (b, t) τ) a v + t' • deriv (fun s => f (a, s) τ) t +
          τ' • deriv (f (a, t)) τ := by
  have h1 : ContDiffAt ℝ ∞ (fun p : (E × ℝ) × ℝ => f p.1 p.2) ((a, t), τ) := by
    obtain ⟨K, g, hg, he⟩ := hf
    have h2 : (fun p : (E × ℝ) × ℝ => f p.1 p.2) =ᶠ[𝓝 ((a, t), τ)]
        fun p => ∑ j : Fin (K + 1), p.2 ^ (j : ℕ) • g j p.1 := by
      filter_upwards [continuous_fst.continuousAt.eventually
        (prod_mem_nhds (hV.mem_nhds ha) (isOpen_Ioo.mem_nhds ht))] with p hp
      exact he p.1.1 hp.1 p.1.2 hp.2 p.2
    refine ContDiffAt.congr_of_eventuallyEq (.sum fun j _ => (contDiffAt_snd.pow _).smul ?_) h2
    obtain ⟨N, α, h, hα, hh, hN⟩ := (hg j).1 a ha t ht
    have h3 : ContDiffAt ℝ ∞ (g j) (a, t) := .congr_of_eventuallyEq (.sum fun i _ =>
      ((hα i).comp (a, t) contDiffAt_fst).smul (hh i).contDiffAt) hN
    exact ContDiffAt.comp (g := g j) ((a, t), τ) h3 contDiffAt_fst
  refine ⟨h1, fun v t' τ' => ?_⟩
  have h2 := (h1.differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun b => f (b, t) τ) _ a := h2.comp (g := fun p : (E × ℝ) × ℝ => f p.1 p.2)
    (f := fun b => ((b, t), τ)) a (((hasFDerivAt_id a).prodMk (hasFDerivAt_const t a)).prodMk
      (hasFDerivAt_const τ a))
  have h4 : HasFDerivAt (fun s => f (a, s) τ) _ t := h2.comp
    (g := fun p : (E × ℝ) × ℝ => f p.1 p.2) (f := fun s => ((a, s), τ)) t
    (((hasFDerivAt_const a t).prodMk (hasFDerivAt_id t)).prodMk (hasFDerivAt_const τ t))
  have h5 : HasFDerivAt (f (a, t)) _ τ := h2.comp (g := fun p : (E × ℝ) × ℝ => f p.1 p.2)
    (f := fun s => ((a, t), s)) τ ((hasFDerivAt_const (a, t) τ).prodMk (hasFDerivAt_id τ))
  rw [h3.fderiv, h4.hasDerivAt.deriv, h5.hasDerivAt.deriv]
  change _ = fderiv ℝ (fun p : (E × ℝ) × ℝ => f p.1 p.2) ((a, t), τ) ((v, 0), 0) +
    t' • fderiv ℝ (fun p : (E × ℝ) × ℝ => f p.1 p.2) ((a, t), τ) ((0, 1), 0) +
      τ' • fderiv ℝ (fun p : (E × ℝ) × ℝ => f p.1 p.2) ((a, t), τ) ((0, 0), 1)
  rw [← map_smul, ← map_smul, ← map_add, ← map_add]
  simp

/-- The derivative of `u ^ κ • f` in the direction `v`, for a ratio `r = s e ^ (y - x)`. -/
lemma fderiv_phase_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ x y r : E → ℝ}
    {s l D d : ℝ} {b : E} {F : (E × ℝ) × ℝ → ℂ}
    (hr : r =ᶠ[𝓝 b] fun b => s * Real.exp (y b - x b)) (hκ : DifferentiableAt ℝ κ b)
    (hx : DifferentiableAt ℝ x b) (hy : DifferentiableAt ℝ y b) (hu : 0 < 1 - D * r b / d)
    (hF : DifferentiableAt ℝ F ((b, r b), l + x b + Real.log (1 - D * r b / d))) (v : E) :
    fderiv ℝ (fun b => Real.exp (κ b * Real.log (1 - D * r b / d)) •
        F ((b, r b), l + x b + Real.log (1 - D * r b / d))) b v =
      Real.exp (κ b * Real.log (1 - D * r b / d)) •
        (fderiv ℝ F ((b, r b), l + x b + Real.log (1 - D * r b / d))
          ((v, r b * (fderiv ℝ y b v - fderiv ℝ x b v)), fderiv ℝ x b v -
            (fderiv ℝ y b v - fderiv ℝ x b v) * (D * r b / d) / (1 - D * r b / d)) +
          (fderiv ℝ κ b v * Real.log (1 - D * r b / d) -
            κ b * ((fderiv ℝ y b v - fderiv ℝ x b v) * (D * r b / d) / (1 - D * r b / d))) •
            F ((b, r b), l + x b + Real.log (1 - D * r b / d))) := by
  have h1 : HasFDerivAt r (r b • (fderiv ℝ y b - fderiv ℝ x b)) b := by
    refine (((hy.hasFDerivAt.sub hx.hasFDerivAt).exp.const_mul s).congr_of_eventuallyEq
      hr).congr_fderiv ?_
    rw [hr.eq_of_nhds, smul_smul]
    rfl
  have h2 : HasFDerivAt (fun b => 1 - D * r b / d) (-(D / d) • r b • (fderiv ℝ y b - fderiv ℝ x b))
      b := by
    refine (((h1.const_mul (D / d)).const_sub 1).congr_of_eventuallyEq
      (.of_forall fun b => ?_)).congr_fderiv (neg_smul _ _).symm
    ring
  have h3 := h2.log hu.ne'
  have h4 := hF.hasFDerivAt.comp
    (f := fun b => ((b, r b), l + x b + Real.log (1 - D * r b / d))) b
    (((hasFDerivAt_id b).prodMk h1).prodMk ((hx.hasFDerivAt.const_add l).add h3))
  refine (congrArg (· v) ((hκ.hasFDerivAt.mul h3).exp.smul h4).fderiv).trans ?_
  have h5 : fderiv ℝ x b v + (1 - D * r b / d)⁻¹ * (-(D / d) * (r b * (fderiv ℝ y b v -
      fderiv ℝ x b v))) = fderiv ℝ x b v -
        (fderiv ℝ y b v - fderiv ℝ x b v) * (D * r b / d) / (1 - D * r b / d) := by ring
  rw [← h5]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, sub_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, Pi.mul_apply, Function.comp_apply]
  rw [smul_add, smul_smul]
  congr 2
  ring

/-- The coefficient is smooth in both variables, and a derivative is again such a coefficient. -/
theorem IsPairAdmissiblePolynomial.fderiv_pairPath (hf : IsPairAdmissiblePolynomial V (d / D) f q)
    (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m) (hD : 0 < D) (hd : 0 < d) {s l : ℝ}
    {b : Config m × Config 1} (hb : b ∈ V) (hs : s * (‖b.2‖ / ‖b.1‖) ∈ Ioo 0 (d / D)) :
    ContDiffAt ℝ ∞ (pairPath D d f s l) b ∧ ∀ v, fderiv ℝ (pairPath D d f s l) b v =
      pairPath D d (pairDirectional D d f v) s l b := by
  have hx := (contDiffOn_log_norm_fst hV').contDiffAt (hV.mem_nhds hb)
  have hu := (contDiffOn_log_norm_snd hV').contDiffAt (hV.mem_nhds hb)
  have hκ := (pairPhaseResidue_contDiffOn D d hV').contDiffAt (hV.mem_nhds hb)
  let r : Config m × Config 1 → ℝ := fun b => s * (‖b.2‖ / ‖b.1‖)
  have hr0 : r =ᶠ[𝓝 b] fun b => s * Real.exp (Real.log ‖b.2‖ - Real.log ‖b.1‖) := by
    filter_upwards [hV.mem_nhds hb] with c hc
    rw [Real.exp_sub, Real.exp_log (norm_pos_iff.2 (hV' hc).2.1),
      Real.exp_log (norm_pos_iff.2 (hV' hc).1)]
  have hr : ContDiffAt ℝ ∞ r b := (contDiffAt_const.mul (hu.sub hx).exp).congr_of_eventuallyEq hr0
  have hu0 : 0 < 1 - D * r b / d := by
    rw [sub_pos, div_lt_one hd, mul_comm]
    exact (lt_div_iff₀ hD).1 hs.2
  have hL0 : ContDiffAt ℝ ∞ (fun b => 1 - D * r b / d) b :=
    contDiffAt_const.sub ((contDiffAt_const.mul hr).div_const d)
  have hL := hL0.log hu0.ne'
  obtain ⟨h1, h2⟩ := hf.contDiffAt_uncurry hV hb hs
    (l + Real.log ‖b.1‖ + Real.log (1 - D * r b / d))
  have hp := (contDiffAt_id.prodMk hr).prodMk ((contDiffAt_const (c := l)).add hx |>.add hL)
  refine ⟨(hκ.mul hL).exp.smul (ContDiffAt.comp
    (g := fun p : ((Config m × Config 1) × ℝ) × ℝ => f p.1 p.2) b h1 hp), fun v => ?_⟩
  refine (fderiv_phase_smul (F := fun p => f p.1 p.2) hr0 (hκ.differentiableAt (by simp))
    (hx.differentiableAt (by simp)) (hu.differentiableAt (by simp)) hu0
    (h1.differentiableAt (by simp)) v).trans ?_
  rw [h2]
  simp only [pairPath]
  congr 1
  simp only [pairDirectional, pairReducedAngular, pairReducedRatio]
  have h3 : 1 - r b / (d / D) = 1 - D * r b / d := by field_simp
  have h4 : r b * pairPhaseResidue D d b / (d / D - r b) =
      pairPhaseResidue D d b * (D * r b / d / (1 - D * r b / d)) := by
    rw [show d / D - r b = d / D * (1 - D * r b / d) by field_simp]
    field_simp
  have h5 : (1 - D * r b / d)⁻¹ - 1 = D * r b / d / (1 - D * r b / d) := by
    rw [eq_div_iff hu0.ne', sub_mul, inv_mul_cancel₀ hu0.ne']
    ring
  simp only [show s * (‖b.2‖ / ‖b.1‖) = r b from rfl, mul_div_assoc _ (D * r b / d)]
  change _ = _ + _ • (r b • _ - (r b * pairPhaseResidue D d b / (d / D - r b)) • _) +
    (_ - _ * ((1 - r b / (d / D))⁻¹ - 1)) • _
  rw [h3, h4, h5]
  generalize D * r b / d / (1 - D * r b / d) = z
  module

/-- Second derivatives of the coefficient. -/
theorem IsPairAdmissiblePolynomial.fderiv_fderiv_pairPath
    (hf : IsPairAdmissiblePolynomial V (d / D) f q) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hD : 0 < D) (hd : 0 < d) {s l : ℝ} {b : Config m × Config 1} (hb : b ∈ V)
    (hs : s * (‖b.2‖ / ‖b.1‖) ∈ Ioo 0 (d / D)) (v v' : Config m × Config 1) :
    fderiv ℝ (fun c => fderiv ℝ (pairPath D d f s l) c v) b v' =
      pairPath D d (pairDirectional D d (pairDirectional D d f v) v') s l b := by
  have h1 : ContinuousAt (fun c : Config m × Config 1 => s * (‖c.2‖ / ‖c.1‖)) b :=
    continuousAt_const.mul (continuous_snd.norm.continuousAt.div continuous_fst.norm.continuousAt
      (norm_ne_zero_iff.2 (hV' hb).1))
  have h2 : (fun c => fderiv ℝ (pairPath D d f s l) c v) =ᶠ[𝓝 b]
      pairPath D d (pairDirectional D d f v) s l := by
    filter_upwards [hV.mem_nhds hb, h1.eventually (isOpen_Ioo.mem_nhds hs)] with c hc hc'
    exact (hf.fderiv_pairPath hV hV' hD hd hc hc').2 v
  rw [h2.fderiv_eq]
  exact ((hf.directional hV hV' hD hd v).fderiv_pairPath hV hV' hD hd hb hs).2 v'

/-! ### The section at ratio zero -/

lemma IsSmoothLaurentSectionAt.pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} {a : E} (hg : IsSmoothLaurentSectionAt g a 0) (k : ℕ) :
    IsSmoothLaurentSectionAt (fun p => g p ^ k) a 0 := by
  induction k with
  | zero => simpa using IsSmoothLaurentSectionAt.of_section (.of_contDiffAt (α := fun _ => (1 : ℝ))
      contDiffAt_const)
  | succ k ih => simpa [pow_succ'] using hg.smul ih

/-- An analytic change of the angles, with a positive analytic factor at the ratio, keeps the
Laurent sections. -/
lemma IsSmoothLaurentSectionAt.comp_analyticAt {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {η : E → E'}
    {ρ : E → ℝ} {a : E} {g : E' × ℝ → ℂ} {q : ℤ}
    (hg : IsSmoothLaurentSectionAt g (η a) q) (hη : AnalyticAt ℝ η a)
    (hρ : AnalyticAt ℝ ρ a) (h0 : 0 < ρ a) :
    IsSmoothLaurentSectionAt (fun p => g (η p.1, p.2 * ρ p.1)) a q := by
  obtain ⟨G, hG, he⟩ := isSmoothLaurentSectionAt_iff.1 hg
  have h1 : AnalyticAt ℝ (fun p : E × ℝ => (η p.1, p.2 * ρ p.1)) (a, 0) :=
    (hη.comp_of_eq analyticAt_fst rfl).prod (analyticAt_snd.mul (hρ.comp_of_eq analyticAt_fst rfl))
  have h2 : ∀ᶠ p : E × ℝ in 𝓝 (a, 0), 0 < ρ p.1 :=
    (hρ.continuousAt.comp continuousAt_fst).eventually (lt_mem_nhds h0)
  have h3 : Tendsto (fun p : E × ℝ => (η p.1, p.2 * ρ p.1)) (𝓝[{p | 0 < p.2}] (a, 0))
      (𝓝[{p | 0 < p.2}] (η a, 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa [ContinuousAt] using h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with p hp hp0
      exact mul_pos hp0 hp
  have h4 : IsSmoothLaurentSectionAt (fun p : E × ℝ => Real.log p.2 + Real.log (ρ p.1)) a 0 := by
    have h5 := IsSmoothLaurentSectionAt.zpow_mul_log_pow (a₀ := a) 0 1
    have h6 : IsSmoothLaurentSectionAt (fun p : E × ℝ => Real.log (ρ p.1)) a 0 :=
      .of_section (.of_analyticAt ((analyticAt_log_comp hρ h0).comp_of_eq analyticAt_fst rfl))
    refine (IsSmoothLaurentSectionAt.sum (f := ![fun p : E × ℝ => p.2 ^ (0 : ℤ) * Real.log p.2 ^ 1,
      fun p => Real.log (ρ p.1)]) (Fin.forall_fin_two.2 ⟨h5, h6⟩)).congr (.of_forall fun p => ?_)
    simp [Fin.sum_univ_two]
  have h5 (j : Fin G.size) : IsSmoothLaurentSectionAt (fun p : E × ℝ => (p.2 ^ G.power j *
      Real.log p.2 ^ 0) • (Real.log p.2 + Real.log (ρ p.1)) ^ G.logPower j •
        (G.angular j (η p.1) * ρ p.1 ^ G.power j) • G.analytic j (η p.1, p.2 * ρ p.1)) a q := by
    have h6 : IsSmoothLaurentSectionAt (fun p : E × ℝ => (G.angular j (η p.1) *
        ρ p.1 ^ G.power j) • G.analytic j (η p.1, p.2 * ρ p.1)) a 0 :=
      .of_section ((IsSmoothAnalyticSectionAt.of_contDiffAt (((G.angular_smooth j).comp a
        hη.contDiffAt).mul (hρ.zpow h0.ne').contDiffAt)).smul (.of_analyticAt
          ((G.analytic_at j).comp_of_eq h1 (by simp))))
    exact ((zpow_mul_log_pow (a₀ := a) (G.power j) 0).smul ((h4.pow _).smul h6)).mono
      (by simpa using hG j)
  refine (IsSmoothLaurentSectionAt.sum h5).congr ?_
  filter_upwards [h3.eventually he, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with p hp hp1 hp0
  refine hp.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_zpow, Real.log_mul (ne_of_gt hp0) hp1.ne', smul_smul, smul_smul]
  congr 1
  ring

/-- At fixed `l` the coefficient is a Laurent section at `s = 0`. -/
theorem IsPairAdmissiblePolynomial.pairPath_section
    (hf : IsPairAdmissiblePolynomial V (d / D) f q) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hD : 0 < D) (hd : 0 < d) (l : ℝ) {a : Config m × Config 1} (ha : a ∈ V) :
    IsSmoothLaurentSectionAt (fun p => pairPath D d f p.2 l p.1) a q := by
  have hT : 0 < d / D := div_pos hd hD
  obtain ⟨K, g, hg, he⟩ := hf
  have hx : AnalyticAt ℝ (fun b : Config m × Config 1 => ‖b.1‖⁻¹) a :=
    (analyticAt_invNorm_euclidean _ (hV' ha).1).comp_of_eq analyticAt_fst rfl
  have hu : AnalyticAt ℝ (fun b : Config m × Config 1 => ‖b.2‖⁻¹) a :=
    (analyticAt_invNorm_euclidean _ (hV' ha).2.1).comp_of_eq analyticAt_snd rfl
  have hx0 : 0 < ‖a.1‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hV' ha).1)
  have hu0 : 0 < ‖a.2‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hV' ha).2.1)
  let ρ : Config m × Config 1 → ℝ := fun b => ‖b.2‖ / ‖b.1‖
  have hρ : AnalyticAt ℝ ρ a := by simpa [ρ, div_eq_mul_inv] using (hu.fun_inv hu0.ne').fun_mul hx
  have hρ0 : 0 < ρ a := div_pos (inv_pos.1 hu0) (inv_pos.1 hx0)
  have h1 : AnalyticAt ℝ (fun p : (Config m × Config 1) × ℝ => 1 - D * (p.2 * ρ p.1) / d) (a, 0) :=
    analyticAt_const.sub ((analyticAt_const.mul (analyticAt_snd.mul
      (hρ.comp_of_eq analyticAt_fst rfl))).div_const)
  have h2 := analyticAt_log_comp h1 (by simp)
  have h3 : AnalyticAt ℝ (fun p : (Config m × Config 1) × ℝ => Real.exp (pairPhaseResidue D d p.1 *
      Real.log (1 - D * (p.2 * ρ p.1) / d))) (a, 0) :=
    (((pairPhaseResidue_analyticAt D d (hV' ha)).comp_of_eq analyticAt_fst rfl).fun_mul h2).rexp'
  have h4 : AnalyticAt ℝ (fun p : (Config m × Config 1) × ℝ => l + -Real.log ‖p.1.1‖⁻¹ +
      Real.log (1 - D * (p.2 * ρ p.1) / d)) (a, 0) :=
    (analyticAt_const.fun_add ((analyticAt_log_comp hx hx0).comp_of_eq
      analyticAt_fst rfl).fun_neg).fun_add h2
  have h5 (j : Fin (K + 1)) := (IsSmoothLaurentSectionAt.of_section (.of_analyticAt
    (h3.fun_mul (h4.fun_pow j)))).smul (((hg j).2.1 a ha).comp_analyticAt analyticAt_id hρ hρ0)
  refine (zero_add q ▸ IsSmoothLaurentSectionAt.sum h5).congr ?_
  have h6 : ∀ᶠ p : (Config m × Config 1) × ℝ in 𝓝 (a, 0), p.1 ∈ V ∧ 0 < ρ p.1 ∧
      p.2 * ρ p.1 < d / D := by
    have h7 : ContinuousAt (fun p : (Config m × Config 1) × ℝ => ρ p.1) (a, 0) :=
      ContinuousAt.comp (g := ρ) (x := (a, (0 : ℝ))) hρ.continuousAt continuousAt_fst
    exact (continuousAt_fst.eventually (hV.mem_nhds ha)).and ((h7.eventually (lt_mem_nhds hρ0)).and
      ((continuousAt_snd.mul h7).eventually (gt_mem_nhds (by simpa using hT))))
  filter_upwards [nhdsWithin_le_nhds h6, self_mem_nhdsWithin] with p hp hp0
  simp only [pairPath]
  rw [he _ hp.1 _ ⟨mul_pos hp0 hp.2.1, hp.2.2⟩, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, Real.log_inv, neg_neg]
  rfl

/-- An analytic change of the angles keeps the class. -/
theorem IsPairAdmissiblePolynomial.comp_analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : Set E} {T : ℝ} {f : E × ℝ → ℝ → ℂ}
    (hf : IsPairAdmissiblePolynomial V T f q) {η : E → E} (hη : ∀ a ∈ V, AnalyticAt ℝ η a)
    (hV : MapsTo η V V) : IsPairAdmissiblePolynomial V T (fun p => f (η p.1, p.2)) q := by
  obtain ⟨K, g, hg, he⟩ := hf
  refine ⟨K, fun j p => g j (η p.1, p.2), fun j => ⟨fun a ha t ht => ?_, fun a ha => ?_,
    fun a ha => ?_⟩, fun a ha t ht τ => he _ (hV ha) t ht τ⟩
  · obtain ⟨N, α, h, hα, hh, he⟩ := (hg j).1 _ (hV ha) t ht
    have h1 : AnalyticAt ℝ (fun p : E × ℝ => (η p.1, p.2)) (a, t) :=
      ((hη a ha).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
    exact ⟨N, fun i => α i ∘ η, fun i p => h i (η p.1, p.2),
      fun i => (hα i).comp a (hη a ha).contDiffAt, fun i => (hh i).comp_of_eq h1 rfl,
      h1.continuousAt.eventually he⟩
  · simpa using ((hg j).2.1 _ (hV ha)).comp_analyticAt (hη a ha) (analyticAt_const (v := 1))
      one_pos
  · obtain ⟨N, hN⟩ := (hg j).2.2 _ (hV ha)
    exact ⟨N, by simpa using hN.comp_analyticAt (hη a ha) (analyticAt_const (v := 1)) one_pos⟩

end MolecularGround
