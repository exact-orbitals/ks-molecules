module

public import MolecularGround.Analysis.PairAdmissibleSection

/-!
# Rules of calculation for smooth-analytic and Laurent sections

A smooth-analytic section is a finite sum of terms `α a • h (a, t)`, where `α` is smooth and `h` is
analytic. A Laurent section at `t = 0` is a finite sum of terms `α a t ^ p (log t) ^ k • h (a, t)`.
Both classes are closed under sums, products with scalar sections and derivatives. For a Laurent
section the derivative in `t` is `t ∂ₜ`, and the least power of `t` does not change.
-/

open Filter Topology Set
open scoped ContDiff

public section

namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### One term -/

/-- The derivative of one term `(α a * m t) • h (a, t)`. -/
lemma fderiv_section_term {α : E → ℝ} {m : ℝ → ℝ} {m' : ℝ} {h : E × ℝ → F} {p : E × ℝ}
    (hα : DifferentiableAt ℝ α p.1) (hm : HasDerivAt m m' p.2) (hh : DifferentiableAt ℝ h p) :
    DifferentiableAt ℝ (fun q : E × ℝ => (α q.1 * m q.2) • h q) p ∧ ∀ w : E × ℝ,
      fderiv ℝ (fun q : E × ℝ => (α q.1 * m q.2) • h q) p w = (fderiv ℝ α p.1 w.1 * m p.2) • h p +
        (α p.1 * (w.2 * m')) • h p + (α p.1 * m p.2) • fderiv ℝ h p w := by
  have h1 : HasFDerivAt (fun q : E × ℝ => α q.1) _ p :=
    hα.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := ℝ))
  have h2 : HasFDerivAt (fun q : E × ℝ => m q.2) _ p :=
    hm.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ))
  have h3 := (h1.fun_mul h2).fun_smul hh.hasFDerivAt
  refine ⟨h3.differentiableAt, fun w => ?_⟩
  rw [h3.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply]
  module

lemma analyticAt_fderiv_apply [CompleteSpace F] {h : E × ℝ → F} {p : E × ℝ}
    (hh : AnalyticAt ℝ h p) (w : E × ℝ) : AnalyticAt ℝ (fun q => fderiv ℝ h q w) p :=
  ((ContinuousLinearMap.apply ℝ F w).analyticAt _).comp hh.fderiv

lemma eventually_differentiableAt_section [CompleteSpace F] {ι : Type*} [Finite ι]
    {α : ι → E → ℝ} {h : ι → E × ℝ → F} {a₀ : E} {t₀ : ℝ} (hα : ∀ i, ContDiffAt ℝ ∞ (α i) a₀)
    (hh : ∀ i, AnalyticAt ℝ (h i) (a₀, t₀)) :
    ∀ᶠ p : E × ℝ in 𝓝 (a₀, t₀), ∀ i, DifferentiableAt ℝ (α i) p.1 ∧ DifferentiableAt ℝ (h i) p :=
  eventually_all.2 fun i => (continuous_fst.continuousAt.eventually
    ((((hα i).of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun _ ha => ha.differentiableAt (by simp))).and
    ((hh i).eventually_analyticAt.mono fun _ hp => hp.differentiableAt)

/-! ### Sections at an inner point -/

namespace IsSmoothAnalyticSectionAt

variable {f g : E × ℝ → F} {a₀ : E} {t₀ : ℝ}

lemma of_fintype {ι : Type*} [Fintype ι] {α : ι → E → ℝ} {h : ι → E × ℝ → F}
    (hα : ∀ i, ContDiffAt ℝ ∞ (α i) a₀) (hh : ∀ i, AnalyticAt ℝ (h i) (a₀, t₀))
    (hf : f =ᶠ[𝓝 (a₀, t₀)] fun p => ∑ i, α i p.1 • h i p) : IsSmoothAnalyticSectionAt f a₀ t₀ := by
  refine ⟨Fintype.card ι, fun j => α ((Fintype.equivFin ι).symm j),
    fun j => h ((Fintype.equivFin ι).symm j), fun j => hα _, fun j => hh _, hf.trans ?_⟩
  exact .of_forall fun p => ((Fintype.equivFin ι).symm.sum_comp fun i => α i p.1 • h i p).symm

/-- A smooth function of the angles is a section. -/
lemma of_contDiffAt {α : E → ℝ} (hα : ContDiffAt ℝ ∞ α a₀) :
    IsSmoothAnalyticSectionAt (fun p : E × ℝ => α p.1) a₀ t₀ :=
  of_fintype (ι := Unit) (α := fun _ => α) (h := fun _ _ => 1) (fun _ => hα)
    (fun _ => analyticAt_const) (.of_forall fun p => by simp)

/-- An analytic function is a section. -/
lemma of_analyticAt (hf : AnalyticAt ℝ f (a₀, t₀)) : IsSmoothAnalyticSectionAt f a₀ t₀ :=
  of_fintype (ι := Unit) (α := fun _ _ => 1) (h := fun _ => f) (fun _ => contDiffAt_const)
    (fun _ => hf) (.of_forall fun p => by simp)

lemma sum {ι : Type*} [Fintype ι] {f : ι → E × ℝ → F}
    (hf : ∀ i, IsSmoothAnalyticSectionAt (f i) a₀ t₀) :
    IsSmoothAnalyticSectionAt (fun p => ∑ i, f i p) a₀ t₀ := by
  choose N α h hα hh he using hf
  refine of_fintype (ι := Σ i, Fin (N i)) (α := fun j => α j.1 j.2) (h := fun j => h j.1 j.2)
    (fun j => hα _ _) (fun j => hh _ _) ?_
  filter_upwards [eventually_all.2 he] with p hp
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => hp i

lemma smul {s : E × ℝ → ℝ} (hs : IsSmoothAnalyticSectionAt s a₀ t₀)
    (hf : IsSmoothAnalyticSectionAt f a₀ t₀) :
    IsSmoothAnalyticSectionAt (fun p => s p • f p) a₀ t₀ := by
  obtain ⟨M, β, k, hβ, hk, hes⟩ := hs
  obtain ⟨N, α, h, hα, hh, he⟩ := hf
  refine of_fintype (ι := Fin M × Fin N) (α := fun j a => β j.1 a * α j.2 a)
    (h := fun j p => k j.1 p • h j.2 p) (fun j => (hβ _).mul (hα _))
    (fun j => (hk _).smul (hh _)) ?_
  filter_upwards [hes, he] with p hp hp'
  rw [hp, hp', Finset.sum_smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul]
  module

lemma differentiableAt (hf : IsSmoothAnalyticSectionAt f a₀ t₀) :
    DifferentiableAt ℝ f (a₀, t₀) := by
  obtain ⟨N, α, h, hα, hh, he⟩ := hf
  refine DifferentiableAt.congr_of_eventuallyEq ?_ he
  exact .fun_sum fun j _ => (((hα j).differentiableAt (by simp)).comp (a₀, t₀)
    differentiableAt_fst).smul (hh j).differentiableAt

/-- The derivative in a fixed direction. -/
lemma fderiv_apply [CompleteSpace F] (hf : IsSmoothAnalyticSectionAt f a₀ t₀) (w : E × ℝ) :
    IsSmoothAnalyticSectionAt (fun p => fderiv ℝ f p w) a₀ t₀ := by
  obtain ⟨N, α, h, hα, hh, he⟩ := hf
  refine of_fintype (ι := Fin N ⊕ Fin N)
    (α := Sum.elim (fun j a => fderiv ℝ (α j) a w.1) α)
    (h := Sum.elim h fun j p => fderiv ℝ (h j) p w) ?_ ?_ ?_
  · rintro (j | j)
    · exact ((hα j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    · exact hα j
  · rintro (j | j)
    · exact hh j
    · exact analyticAt_fderiv_apply (hh j) w
  · filter_upwards [he.eventuallyEq_nhds, eventually_differentiableAt_section hα hh]
      with p hp hp'
    obtain ⟨hp1, hp2⟩ := forall_and.1 hp'
    have h3 := fun j =>
      fderiv_section_term (m := fun _ => 1) (hp1 j) (hasDerivAt_const p.2 1) (hp2 j)
    simp only [mul_one, mul_zero, zero_smul, add_zero] at h3
    rw [hp.fderiv_eq, fderiv_fun_sum fun j _ => (h3 j).1, sum_apply,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (h3 j).2 w

end IsSmoothAnalyticSectionAt

/-! ### Laurent sections -/

/-- A Laurent section, with any finite set of indices and a filter in place of a radius. -/
lemma isSmoothLaurentSectionAt_iff {f : E × ℝ → F} {a₀ : E} {q : ℤ} :
    IsSmoothLaurentSectionAt f a₀ q ↔ ∃ G : JointLaurentSection E F a₀, (∀ j, q ≤ G.power j) ∧
      ∀ᶠ p in 𝓝[{p : E × ℝ | 0 < p.2}] (a₀, 0), f p = G.eval p.1 p.2 := by
  refine exists_congr fun G => and_congr_right fun _ => ?_
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine exists_congr fun δ => and_congr_right fun _ =>
    ⟨fun h p hp => ?_, fun h a v ha hv hv' => ?_⟩
  · have h1 := hp.1
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq, sub_zero] at h1
    exact h p.1 p.2 h1.1 hp.2 ((le_abs_self _).trans_lt h1.2)
  · have h1 : (a, v) ∈ Metric.ball (a₀, (0 : ℝ)) δ ∩ {p : E × ℝ | 0 < p.2} := by
      refine ⟨?_, hv⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq, sub_zero,
        abs_of_pos hv]
      exact ⟨ha, hv'⟩
    exact h h1

namespace IsSmoothLaurentSectionAt

variable {f g : E × ℝ → F} {a₀ : E} {q r : ℤ}

lemma of_fintype {ι : Type*} [Fintype ι] {α : ι → E → ℝ} {h : ι → E × ℝ → F} {n : ι → ℤ}
    {k : ι → ℕ} (hn : ∀ i, q ≤ n i) (hα : ∀ i, ContDiffAt ℝ ∞ (α i) a₀)
    (hh : ∀ i, AnalyticAt ℝ (h i) (a₀, 0)) (hf : ∀ᶠ p in 𝓝[{p : E × ℝ | 0 < p.2}] (a₀, 0),
      f p = ∑ i, (α i p.1 * (p.2 ^ n i * Real.log p.2 ^ k i)) • h i p) :
    IsSmoothLaurentSectionAt f a₀ q := by
  let e := (Fintype.equivFin ι).symm
  refine isSmoothLaurentSectionAt_iff.2 ⟨⟨Fintype.card ι, fun j => α (e j), fun j => hα _,
    fun j => h (e j), fun j => hh _, fun j => n (e j), fun j => k (e j)⟩, fun j => hn _,
    hf.mono fun p hp => hp.trans ?_⟩
  exact (e.sum_comp fun i => (α i p.1 * (p.2 ^ n i * Real.log p.2 ^ k i)) • h i p).symm

lemma mono (hf : IsSmoothLaurentSectionAt f a₀ q) (h : r ≤ q) :
    IsSmoothLaurentSectionAt f a₀ r := by
  obtain ⟨G, hG, he⟩ := hf
  exact ⟨G, fun j => h.trans (hG j), he⟩

lemma congr (hf : IsSmoothLaurentSectionAt f a₀ q)
    (h : ∀ᶠ p in 𝓝[{p : E × ℝ | 0 < p.2}] (a₀, 0), g p = f p) :
    IsSmoothLaurentSectionAt g a₀ q := by
  obtain ⟨G, hG, he⟩ := isSmoothLaurentSectionAt_iff.1 hf
  exact isSmoothLaurentSectionAt_iff.2 ⟨G, hG, (h.and he).mono fun _ hp => hp.1.trans hp.2⟩

/-- A section at the end point has only nonnegative powers. -/
lemma of_section (hf : IsSmoothAnalyticSectionAt f a₀ 0) : IsSmoothLaurentSectionAt f a₀ 0 := by
  obtain ⟨N, α, h, hα, hh, he⟩ := hf
  exact of_fintype (n := fun _ => 0) (k := fun _ => 0) (fun _ => le_rfl) hα hh
    (nhdsWithin_le_nhds (he.mono fun p hp => by simpa using hp))

/-- A power of `t` times a power of `log t`. -/
lemma zpow_mul_log_pow (n : ℤ) (k : ℕ) :
    IsSmoothLaurentSectionAt (fun p : E × ℝ => p.2 ^ n * Real.log p.2 ^ k) a₀ n :=
  of_fintype (ι := Unit) (α := fun _ _ => 1) (h := fun _ _ => 1) (n := fun _ => n) (k := fun _ => k)
    (fun _ => le_rfl) (fun _ => contDiffAt_const) (fun _ => analyticAt_const)
    (.of_forall fun p => by simp)

lemma sum {ι : Type*} [Fintype ι] {f : ι → E × ℝ → F}
    (hf : ∀ i, IsSmoothLaurentSectionAt (f i) a₀ q) :
    IsSmoothLaurentSectionAt (fun p => ∑ i, f i p) a₀ q := by
  choose G hG he using fun i => isSmoothLaurentSectionAt_iff.1 (hf i)
  refine of_fintype (ι := Σ i, Fin (G i).size) (α := fun j => (G j.1).angular j.2)
    (h := fun j => (G j.1).analytic j.2) (n := fun j => (G j.1).power j.2)
    (k := fun j => (G j.1).logPower j.2) (fun j => hG _ _) (fun j => (G j.1).angular_smooth _)
    (fun j => (G j.1).analytic_at _) ?_
  filter_upwards [eventually_all.2 he] with p hp
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => hp i

lemma smul {s : E × ℝ → ℝ} (hs : IsSmoothLaurentSectionAt s a₀ q)
    (hf : IsSmoothLaurentSectionAt f a₀ r) :
    IsSmoothLaurentSectionAt (fun p => s p • f p) a₀ (q + r) := by
  obtain ⟨S, hS, hes⟩ := isSmoothLaurentSectionAt_iff.1 hs
  obtain ⟨G, hG, he⟩ := isSmoothLaurentSectionAt_iff.1 hf
  refine of_fintype (ι := Fin S.size × Fin G.size)
    (α := fun j a => S.angular j.1 a * G.angular j.2 a)
    (h := fun j p => S.analytic j.1 p • G.analytic j.2 p)
    (n := fun j => S.power j.1 + G.power j.2) (k := fun j => S.logPower j.1 + G.logPower j.2)
    (fun j => add_le_add (hS _) (hG _)) (fun j => (S.angular_smooth _).mul (G.angular_smooth _))
    (fun j => (S.analytic_at _).smul (G.analytic_at _)) ?_
  filter_upwards [hes, he, self_mem_nhdsWithin] with p hp hp' hp0
  rw [hp, hp', JointLaurentSection.eval, JointLaurentSection.eval, Finset.sum_smul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul, zpow_add₀ (ne_of_gt hp0), pow_add]
  module

/-- The derivatives of a Laurent section near the end point. -/
lemma eventually_fderiv [CompleteSpace F] (G : JointLaurentSection E F a₀)
    (he : ∀ᶠ p in 𝓝[{p : E × ℝ | 0 < p.2}] (a₀, 0), f p = G.eval p.1 p.2) :
    ∀ᶠ p in 𝓝[{p : E × ℝ | 0 < p.2}] (a₀, 0), DifferentiableAt ℝ f p ∧ ∀ w : E × ℝ,
      fderiv ℝ f p w = ∑ j, ((fderiv ℝ (G.angular j) p.1 w.1 *
        (p.2 ^ G.power j * Real.log p.2 ^ G.logPower j)) • G.analytic j p +
        (G.angular j p.1 * (w.2 * (p.2 ^ G.power j * (G.power j * Real.log p.2 ^ G.logPower j +
          G.logPower j * Real.log p.2 ^ (G.logPower j - 1)) / p.2))) • G.analytic j p +
        (G.angular j p.1 * (p.2 ^ G.power j * Real.log p.2 ^ G.logPower j)) •
          fderiv ℝ (G.analytic j) p w) := by
  have hW : IsOpen {p : E × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  filter_upwards [eventually_eventually_nhdsWithin.2 he, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_differentiableAt_section G.angular_smooth G.analytic_at)]
    with p hp hp0 hp'
  rw [hW.nhdsWithin_eq hp0] at hp
  have hp1 : f =ᶠ[𝓝 p] fun p => ∑ j, (G.angular j p.1 *
      (p.2 ^ G.power j * Real.log p.2 ^ G.logPower j)) • G.analytic j p := hp
  have hm (j : Fin G.size) : HasDerivAt (fun t : ℝ => t ^ G.power j * Real.log t ^ G.logPower j)
      (p.2 ^ G.power j * (G.power j * Real.log p.2 ^ G.logPower j +
          G.logPower j * Real.log p.2 ^ (G.logPower j - 1)) / p.2) p.2 := by
    have hp0' : p.2 ≠ 0 := ne_of_gt hp0
    convert (hasDerivAt_zpow (G.power j) p.2 (.inl hp0')).mul
      ((Real.hasDerivAt_log hp0').fun_pow (G.logPower j)) using 1
    rw [zpow_sub_one₀ hp0']
    field_simp
  have h3 := fun j => fderiv_section_term (hp' j).1 (hm j) (hp' j).2
  refine ⟨(DifferentiableAt.fun_sum fun j _ => (h3 j).1).congr_of_eventuallyEq hp1, fun w => ?_⟩
  rw [hp1.fderiv_eq, fderiv_fun_sum fun j _ => (h3 j).1, sum_apply]
  exact Finset.sum_congr rfl fun j _ => (h3 j).2 w

/-- The derivative in the angles does not change the least power of `t`. -/
lemma fderiv_angular [CompleteSpace F] (hf : IsSmoothLaurentSectionAt f a₀ q) (v : E) :
    IsSmoothLaurentSectionAt (fun p => fderiv ℝ f p (v, 0)) a₀ q := by
  obtain ⟨G, hG, he⟩ := isSmoothLaurentSectionAt_iff.1 hf
  refine of_fintype (ι := Fin G.size ⊕ Fin G.size)
    (α := Sum.elim (fun j a => fderiv ℝ (G.angular j) a v) G.angular)
    (h := Sum.elim G.analytic fun j p => fderiv ℝ (G.analytic j) p (v, 0))
    (n := Sum.elim G.power G.power) (k := Sum.elim G.logPower G.logPower) ?_ ?_ ?_ ?_
  · rintro (j | j) <;> exact hG j
  · rintro (j | j)
    · exact ((G.angular_smooth j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    · exact G.angular_smooth j
  · rintro (j | j)
    · exact G.analytic_at j
    · exact analyticAt_fderiv_apply (G.analytic_at j) _
  · filter_upwards [eventually_fderiv G he] with p hp
    rw [hp.2, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp

/-- The derivative `t ∂ₜ` does not change the least power of `t`. -/
lemma fderiv_radial [CompleteSpace F] (hf : IsSmoothLaurentSectionAt f a₀ q) :
    IsSmoothLaurentSectionAt (fun p => p.2 • fderiv ℝ f p (0, 1)) a₀ q := by
  obtain ⟨G, hG, he⟩ := isSmoothLaurentSectionAt_iff.1 hf
  refine of_fintype (ι := Fin G.size ⊕ Fin G.size ⊕ Fin G.size)
    (α := Sum.elim G.angular (Sum.elim G.angular G.angular))
    (h := Sum.elim (fun j p => (G.power j : ℝ) • G.analytic j p)
      (Sum.elim (fun j p => (G.logPower j : ℝ) • G.analytic j p)
        fun j p => p.2 • fderiv ℝ (G.analytic j) p (0, 1)))
    (n := Sum.elim G.power (Sum.elim G.power G.power))
    (k := Sum.elim G.logPower (Sum.elim (fun j => G.logPower j - 1) G.logPower)) ?_ ?_ ?_ ?_
  · rintro (j | j | j) <;> exact hG j
  · rintro (j | j | j) <;> exact G.angular_smooth j
  · rintro (j | j | j)
    · exact analyticAt_const.smul (G.analytic_at j)
    · exact analyticAt_const.smul (G.analytic_at j)
    · exact analyticAt_snd.smul (analyticAt_fderiv_apply (G.analytic_at j) _)
  · filter_upwards [eventually_fderiv G he, self_mem_nhdsWithin] with p hp hp0
    have hp0' : p.2 ≠ 0 := ne_of_gt hp0
    rw [hp.2, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, map_zero, zero_mul, zero_smul, zero_add, one_mul,
      smul_add, smul_smul]
    rw [← add_assoc, ← add_smul]
    congr 2
    · field_simp
    · ring

end IsSmoothLaurentSectionAt

end MolecularGround
