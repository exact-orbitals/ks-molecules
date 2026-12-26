module

public import MolecularGround.Analysis.PairAdmissibleLocal
public import MolecularGround.Analysis.PairNonparallelTube

/-!
# Rules of calculation for admissible functions

`IsPairAdmissibleRatio V T f q` and `IsPairAdmissiblePolynomial V T f q` are closed under sums,
products with scalar functions of the same class, and derivatives in the angles, in `t` (as `t ∂ₜ`)
and in `τ`. The derivatives keep the least power `q` of `t` at `t = 0`.
-/

open Filter Topology Set
open scoped ContDiff

public section

namespace MolecularGround

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} {T : ℝ}

lemma analyticAt_log_comp {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (h : 0 < f x) :
    AnalyticAt ℝ (fun y => Real.log (f y)) x :=
  (analyticAt_log h).fun_comp hf

/-! ### Functions of the angles and the ratio -/

/-- The coordinate `s = 1 - t / T` at the end point `t = T`. -/
lemma hasFDerivAt_endpoint (T : ℝ) (p : E × ℝ) :
    HasFDerivAt (fun p : E × ℝ => (p.1, T * (1 - p.2)))
      ((ContinuousLinearMap.fst ℝ E ℝ).prod (-T • ContinuousLinearMap.snd ℝ E ℝ)) p := by
  refine hasFDerivAt_fst.prodMk ?_
  have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub 1).const_mul T
  convert h using 1
  module

lemma IsSmoothAnalyticSectionAt.endpoint {f : E × ℝ → F} {a : E}
    (hf : IsSmoothAnalyticSectionAt f a T) :
    IsSmoothAnalyticSectionAt (fun p => f (p.1, T * (1 - p.2))) a 0 := by
  obtain ⟨N, α, h, hα, hh, he⟩ := hf
  have h1 : AnalyticAt ℝ (fun p : E × ℝ => (p.1, T * (1 - p.2))) (a, 0) :=
    analyticAt_fst.prod (analyticAt_const.mul (analyticAt_const.sub analyticAt_snd))
  have h2 : ((a, (0 : ℝ)).1, T * (1 - (a, (0 : ℝ)).2)) = (a, T) := by simp
  refine ⟨N, α, fun j p => h j (p.1, T * (1 - p.2)), hα, fun j => ?_, ?_⟩
  · exact AnalyticAt.fun_comp_of_eq (hh j) h1 h2
  · have h3 := h1.continuousAt.tendsto
    rw [h2] at h3
    exact h3.eventually he

namespace IsPairAdmissibleRatio

variable {f g : E × ℝ → F} {q r : ℤ}

lemma mono (hf : IsPairAdmissibleRatio V T f q) (h : r ≤ q) : IsPairAdmissibleRatio V T f r :=
  ⟨hf.1, fun a ha => (hf.2.1 a ha).mono h, hf.2.2⟩

/-- A function that is a section on the closed interval is admissible. -/
lemma of_section (hT : 0 < T) (hf : ∀ a ∈ V, ∀ t ∈ Icc 0 T, IsSmoothAnalyticSectionAt f a t) :
    IsPairAdmissibleRatio V T f 0 :=
  ⟨fun a ha t ht => hf a ha t (Ioo_subset_Icc_self ht),
    fun a ha => .of_section (hf a ha 0 ⟨le_rfl, hT.le⟩),
    fun a ha => ⟨0, .of_section (hf a ha T ⟨hT.le, le_rfl⟩).endpoint⟩⟩

/-- A smooth function of the angles is admissible. -/
lemma of_contDiffOn (hV : IsOpen V) (hT : 0 < T) {α : E → ℝ} (hα : ContDiffOn ℝ ∞ α V) :
    IsPairAdmissibleRatio V T (fun p : E × ℝ => α p.1) 0 :=
  of_section hT fun _ ha _ _ => .of_contDiffAt (hα.contDiffAt (hV.mem_nhds ha))

/-- An analytic function on the closed interval is admissible. -/
lemma of_analyticAt (hT : 0 < T) (hf : ∀ a ∈ V, ∀ t ∈ Icc 0 T, AnalyticAt ℝ f (a, t)) :
    IsPairAdmissibleRatio V T f 0 :=
  of_section hT fun a ha t ht => .of_analyticAt (hf a ha t ht)

lemma sum {ι : Type*} [Fintype ι] {f : ι → E × ℝ → F}
    (hf : ∀ i, IsPairAdmissibleRatio V T (f i) q) :
    IsPairAdmissibleRatio V T (fun p => ∑ i, f i p) q := by
  refine ⟨fun a ha t ht => .sum fun i => (hf i).1 a ha t ht, fun a ha => .sum fun i =>
    (hf i).2.1 a ha, fun a ha => ?_⟩
  choose N hN using fun i => (hf i).2.2 a ha
  obtain ⟨M, hM⟩ := (finite_range N).bddBelow
  exact ⟨M, .sum fun i => (hN i).mono (hM (mem_range_self i))⟩

lemma add (hf : IsPairAdmissibleRatio V T f q) (hg : IsPairAdmissibleRatio V T g q) :
    IsPairAdmissibleRatio V T (fun p => f p + g p) q := by
  simpa using sum (f := ![f, g]) (Fin.forall_fin_two.2 ⟨hf, hg⟩)

lemma smul {s : E × ℝ → ℝ} (hs : IsPairAdmissibleRatio V T s q)
    (hf : IsPairAdmissibleRatio V T f r) :
    IsPairAdmissibleRatio V T (fun p => s p • f p) (q + r) := by
  refine ⟨fun a ha t ht => (hs.1 a ha t ht).smul (hf.1 a ha t ht), fun a ha =>
    (hs.2.1 a ha).smul (hf.2.1 a ha), fun a ha => ?_⟩
  obtain ⟨M, hM⟩ := hs.2.2 a ha
  obtain ⟨N, hN⟩ := hf.2.2 a ha
  exact ⟨M + N, hM.smul hN⟩

lemma const_smul (hf : IsPairAdmissibleRatio V T f q) (c : ℝ) :
    IsPairAdmissibleRatio V T (fun p => c • f p) q := by
  have h1 (a : E) (t : ℝ) : IsSmoothAnalyticSectionAt (fun _ => c) a t :=
    .of_analyticAt analyticAt_const
  refine ⟨fun a ha t ht => (h1 a t).smul (hf.1 a ha t ht), fun a ha => ?_, fun a ha => ?_⟩
  · simpa using (IsSmoothLaurentSectionAt.of_section (h1 a 0)).smul (hf.2.1 a ha)
  · obtain ⟨N, hN⟩ := hf.2.2 a ha
    exact ⟨0 + N, (IsSmoothLaurentSectionAt.of_section (h1 a 0)).smul hN⟩

/-- `log t` is admissible. -/
lemma log_ratio (hT : 0 < T) : IsPairAdmissibleRatio V T (fun p : E × ℝ => Real.log p.2) 0 := by
  refine ⟨fun a _ t ht => .of_analyticAt (analyticAt_log_comp analyticAt_snd ht.1),
    fun a _ => by simpa using IsSmoothLaurentSectionAt.zpow_mul_log_pow (a₀ := a) 0 1,
    fun a _ => ⟨0, .of_section (IsSmoothAnalyticSectionAt.endpoint
      (.of_analyticAt (analyticAt_log_comp analyticAt_snd hT)))⟩⟩

lemma analyticAt_one_sub_div (p : E × ℝ) : AnalyticAt ℝ (fun p : E × ℝ => 1 - p.2 / T) p :=
  analyticAt_const.sub (analyticAt_snd.div_const)

/-- `log u` with `u = 1 - t / T` is admissible. -/
lemma log_one_sub (hT : 0 < T) :
    IsPairAdmissibleRatio V T (fun p : E × ℝ => Real.log (1 - p.2 / T)) 0 := by
  have h1 (a : E) {t : ℝ} (ht : t < T) :
      AnalyticAt ℝ (fun p : E × ℝ => Real.log (1 - p.2 / T)) (a, t) :=
    analyticAt_log_comp (analyticAt_one_sub_div _) (sub_pos.2 ((div_lt_one hT).2 ht))
  refine ⟨fun a _ t ht => .of_analyticAt (h1 a ht.2), fun a _ => .of_section (.of_analyticAt
    (h1 a hT)), fun a _ => ⟨0, (IsSmoothLaurentSectionAt.zpow_mul_log_pow (a₀ := a) 0 1).congr
    (.of_forall fun p => ?_)⟩⟩
  beta_reduce
  rw [mul_div_cancel_left₀ _ hT.ne', sub_sub_cancel, zpow_zero, pow_one, one_mul]

/-- `1 / u` with `u = 1 - t / T` is admissible. -/
lemma inv_one_sub (hT : 0 < T) :
    IsPairAdmissibleRatio V T (fun p : E × ℝ => (1 - p.2 / T)⁻¹) 0 := by
  have h1 (a : E) {t : ℝ} (ht : t < T) :
      AnalyticAt ℝ (fun p : E × ℝ => (1 - p.2 / T)⁻¹) (a, t) :=
    (analyticAt_one_sub_div _).inv (sub_pos.2 ((div_lt_one hT).2 ht)).ne'
  refine ⟨fun a _ t ht => .of_analyticAt (h1 a ht.2), fun a _ => .of_section (.of_analyticAt
    (h1 a hT)), fun a _ => ⟨-1, (IsSmoothLaurentSectionAt.zpow_mul_log_pow (a₀ := a) (-1) 0).congr
    (.of_forall fun p => ?_)⟩⟩
  beta_reduce
  rw [mul_div_cancel_left₀ _ hT.ne', sub_sub_cancel, zpow_neg_one, pow_zero, mul_one]

lemma differentiableAt (hf : IsPairAdmissibleRatio V T f q) {a : E} (ha : a ∈ V) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : DifferentiableAt ℝ f (a, t) :=
  (hf.1 a ha t ht).differentiableAt

/-- Near the end point the function is differentiable in the coordinate `s = 1 - t / T`. -/
lemma eventually_fderiv_endpoint (hf : IsPairAdmissibleRatio V T f q) (hV : IsOpen V) (hT : 0 < T)
    {a : E} (ha : a ∈ V) : ∀ᶠ p in 𝓝[{p : E × ℝ | 0 < p.2}] (a, 0), ∀ w : E × ℝ,
      fderiv ℝ (fun p : E × ℝ => f (p.1, T * (1 - p.2))) p w =
        fderiv ℝ f (p.1, T * (1 - p.2)) (w.1, -T * w.2) := by
  have h1 : ∀ᶠ p : E × ℝ in 𝓝 (a, 0), p.1 ∈ V ∧ p.2 < 1 :=
    (continuous_fst.continuousAt.eventually (hV.mem_nhds ha)).and
      (continuous_snd.continuousAt.eventually (Iio_mem_nhds zero_lt_one))
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with p hp hp0 w
  have h2 : T * (1 - p.2) ∈ Ioo 0 T :=
    ⟨mul_pos hT (sub_pos.2 hp.2), mul_lt_of_lt_one_right hT (sub_lt_self _ hp0)⟩
  have h3 : HasFDerivAt (fun p : E × ℝ => f (p.1, T * (1 - p.2))) _ p :=
    (hf.differentiableAt hp.1 h2).hasFDerivAt.comp p (hasFDerivAt_endpoint T p)
  rw [h3.fderiv]
  simp

/-- The derivative in the angles is admissible. -/
lemma fderiv_angular [CompleteSpace F] (hf : IsPairAdmissibleRatio V T f q) (hV : IsOpen V)
    (hT : 0 < T) (v : E) : IsPairAdmissibleRatio V T (fun p => fderiv ℝ f p (v, 0)) q := by
  refine ⟨fun a ha t ht => (hf.1 a ha t ht).fderiv_apply _,
    fun a ha => (hf.2.1 a ha).fderiv_angular v, fun a ha => ?_⟩
  obtain ⟨N, hN⟩ := hf.2.2 a ha
  exact ⟨N, (hN.fderiv_angular v).congr ((hf.eventually_fderiv_endpoint hV hT ha).mono
    fun p hp => by simp [hp])⟩

/-- The derivative `t ∂ₜ` is admissible. -/
lemma fderiv_radial [CompleteSpace F] (hf : IsPairAdmissibleRatio V T f q) (hV : IsOpen V)
    (hT : 0 < T) : IsPairAdmissibleRatio V T (fun p => p.2 • fderiv ℝ f p (0, 1)) q := by
  refine ⟨fun a ha t ht => .smul (.of_analyticAt analyticAt_snd) ((hf.1 a ha t ht).fderiv_apply _),
    fun a ha => (hf.2.1 a ha).fderiv_radial, fun a ha => ?_⟩
  obtain ⟨N, hN⟩ := hf.2.2 a ha
  have h1 : IsSmoothLaurentSectionAt (fun p : E × ℝ => (p.2 - 1) • (p.2 ^ (-1 : ℤ) *
      Real.log p.2 ^ 0)) a (0 + -1) :=
    .smul (.of_section (.of_analyticAt (analyticAt_snd.sub analyticAt_const)))
      (.zpow_mul_log_pow _ _)
  refine ⟨0 + -1 + N, (h1.smul hN.fderiv_radial).congr ?_⟩
  filter_upwards [hf.eventually_fderiv_endpoint hV hT ha, self_mem_nhdsWithin] with p hp hp0
  have h2 : ((0 : E), -T * (1 : ℝ)) = -T • ((0 : E), (1 : ℝ)) := by simp
  rw [hp, h2, map_smul, smul_smul, smul_smul]
  congr 1
  have h3 : p.2 ≠ 0 := ne_of_gt hp0
  simp only [zpow_neg_one, pow_zero, smul_eq_mul]
  field_simp
  ring

end IsPairAdmissibleRatio

/-! ### Polynomials in `τ` -/

namespace IsPairAdmissiblePolynomial

variable {f g : E × ℝ → ℝ → F} {q r : ℤ}

lemma of_fintype {ι : Type*} [Fintype ι] {n : ι → ℕ} {g : ι → E × ℝ → F}
    (hg : ∀ i, IsPairAdmissibleRatio V T (g i) q)
    (hf : ∀ a ∈ V, ∀ t ∈ Ioo 0 T, ∀ τ : ℝ, f (a, t) τ = ∑ i, τ ^ n i • g i (a, t)) :
    IsPairAdmissiblePolynomial V T f q := by
  let e (i : ι) : Fin (Finset.univ.sup n + 1) :=
    ⟨n i, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  classical
  refine ⟨_, fun j p => ∑ i : {i // e i = j}, g i p, fun j => .sum fun i => hg i,
    fun a ha t ht τ => ?_⟩
  rw [hf a ha t ht, ← Fintype.sum_fiberwise e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [show n i = j from congrArg Fin.val i.2]

/-- A function that does not depend on `τ`. -/
lemma of_ratio {g : E × ℝ → F} (hg : IsPairAdmissibleRatio V T g q) :
    IsPairAdmissiblePolynomial V T (fun p _ => g p) q :=
  of_fintype (ι := Unit) (n := fun _ => 0) (fun _ => hg) fun a _ t _ τ => by simp

lemma congr (hf : IsPairAdmissiblePolynomial V T f q)
    (h : ∀ a ∈ V, ∀ t ∈ Ioo 0 T, ∀ τ : ℝ, g (a, t) τ = f (a, t) τ) :
    IsPairAdmissiblePolynomial V T g q := by
  obtain ⟨K, k, hk, he⟩ := hf
  exact ⟨K, k, hk, fun a ha t ht τ => (h a ha t ht τ).trans (he a ha t ht τ)⟩

lemma mono (hf : IsPairAdmissiblePolynomial V T f q) (h : r ≤ q) :
    IsPairAdmissiblePolynomial V T f r := by
  obtain ⟨K, k, hk, he⟩ := hf
  exact ⟨K, k, fun j => (hk j).mono h, he⟩

lemma sum {ι : Type*} [Fintype ι] {f : ι → E × ℝ → ℝ → F}
    (hf : ∀ i, IsPairAdmissiblePolynomial V T (f i) q) :
    IsPairAdmissiblePolynomial V T (fun p τ => ∑ i, f i p τ) q := by
  choose K g hg he using hf
  refine of_fintype (ι := Σ i, Fin (K i + 1)) (n := fun j => j.2) (g := fun j => g j.1 j.2)
    (fun j => hg _ _) fun a ha t ht τ => ?_
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => he i a ha t ht τ

lemma add (hf : IsPairAdmissiblePolynomial V T f q) (hg : IsPairAdmissiblePolynomial V T g q) :
    IsPairAdmissiblePolynomial V T (fun p τ => f p τ + g p τ) q := by
  simpa using sum (f := ![f, g]) (Fin.forall_fin_two.2 ⟨hf, hg⟩)

lemma smul {s : E × ℝ → ℝ → ℝ} (hs : IsPairAdmissiblePolynomial V T s q)
    (hf : IsPairAdmissiblePolynomial V T f r) :
    IsPairAdmissiblePolynomial V T (fun p τ => s p τ • f p τ) (q + r) := by
  obtain ⟨M, k, hk, hes⟩ := hs
  obtain ⟨N, g, hg, he⟩ := hf
  refine of_fintype (ι := Fin (M + 1) × Fin (N + 1)) (n := fun j => j.1 + j.2)
    (g := fun j p => k j.1 p • g j.2 p) (fun j => (hk _).smul (hg _)) fun a ha t ht τ => ?_
  rw [hes a ha t ht, he a ha t ht, Finset.sum_smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul, pow_add]
  module

/-- The variable `τ` is admissible. -/
lemma tau (hT : 0 < T) : IsPairAdmissiblePolynomial V T (fun (_ : E × ℝ) τ => τ) 0 :=
  of_fintype (ι := Unit) (n := fun _ => 1) (g := fun _ _ => 1)
    (fun _ => .of_analyticAt hT fun _ _ _ _ => analyticAt_const) fun a _ t _ τ => by simp

/-- The derivative in `τ` is admissible. -/
lemma deriv_tau (hf : IsPairAdmissiblePolynomial V T f q) :
    IsPairAdmissiblePolynomial V T (fun p τ => deriv (f p) τ) q := by
  obtain ⟨K, g, hg, he⟩ := hf
  refine of_fintype (n := fun j : Fin (K + 1) => (j : ℕ) - 1)
    (g := fun j p => ((j : ℕ) : ℝ) • g j p)
    (fun j => (hg j).const_smul _) fun a ha t ht τ => ?_
  rw [funext (he a ha t ht)]
  have h1 := HasDerivAt.fun_sum fun (j : Fin (K + 1)) (_ : j ∈ Finset.univ) =>
    (hasDerivAt_pow (j : ℕ) τ).smul_const (g j (a, t))
  rw [h1.deriv]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]

/-- For fixed `τ` the function is differentiable, term by term. -/
lemma exists_fderiv (hf : IsPairAdmissiblePolynomial V T f q) (hV : IsOpen V) :
    ∃ (K : ℕ) (g : Fin (K + 1) → E × ℝ → F), (∀ j, IsPairAdmissibleRatio V T (g j) q) ∧
      ∀ a ∈ V, ∀ t ∈ Ioo 0 T, ∀ τ : ℝ, DifferentiableAt ℝ (fun p => f p τ) (a, t) ∧
        ∀ w, fderiv ℝ (fun p => f p τ) (a, t) w =
          ∑ j : Fin (K + 1), τ ^ (j : ℕ) • fderiv ℝ (g j) (a, t) w := by
  obtain ⟨K, g, hg, he⟩ := hf
  refine ⟨K, g, hg, fun a ha t ht τ => ?_⟩
  have h1 : (fun p => f p τ) =ᶠ[𝓝 (a, t)] fun p => ∑ j : Fin (K + 1), τ ^ (j : ℕ) • g j p := by
    filter_upwards [(hV.prod isOpen_Ioo).mem_nhds (show (a, t) ∈ V ×ˢ Ioo 0 T from ⟨ha, ht⟩)]
      with p hp using he p.1 hp.1 p.2 hp.2 τ
  have h2 (j : Fin (K + 1)) : DifferentiableAt ℝ (fun p => τ ^ (j : ℕ) • g j p) (a, t) :=
    ((hg j).differentiableAt ha ht).const_smul _
  refine ⟨(DifferentiableAt.fun_sum fun j _ => h2 j).congr_of_eventuallyEq h1, fun w => ?_⟩
  rw [h1.fderiv_eq, fderiv_fun_sum fun j _ => h2 j, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_const_smul ((hg j).differentiableAt ha ht), smul_apply]

lemma differentiableAt (hf : IsPairAdmissiblePolynomial V T f q) (hV : IsOpen V) {a : E}
    (ha : a ∈ V) {t : ℝ} (ht : t ∈ Ioo 0 T) (τ : ℝ) :
    DifferentiableAt ℝ (fun p => f p τ) (a, t) := by
  obtain ⟨_, _, _, h⟩ := hf.exists_fderiv hV
  exact (h a ha t ht τ).1

/-- The derivative in the angles is admissible. -/
lemma fderiv_angular [CompleteSpace F] (hf : IsPairAdmissiblePolynomial V T f q) (hV : IsOpen V)
    (hT : 0 < T) (v : E) :
    IsPairAdmissiblePolynomial V T (fun p τ => fderiv ℝ (fun a => f (a, p.2) τ) p.1 v) q := by
  obtain ⟨K, g, hg, h⟩ := hf.exists_fderiv hV
  refine of_fintype (n := fun j : Fin (K + 1) => (j : ℕ))
    (fun j => (hg j).fderiv_angular hV hT v) fun a ha t ht τ => ?_
  have h1 : HasFDerivAt (fun b => f (b, t) τ) _ a :=
    HasFDerivAt.comp (g := fun p => f p τ) (f := fun b => (b, t)) a
      (h a ha t ht τ).1.hasFDerivAt (hasFDerivAt_prodMk_left a t)
  rw [← (h a ha t ht τ).2, h1.fderiv]
  simp

/-- The derivative `t ∂ₜ` is admissible. -/
lemma deriv_radial [CompleteSpace F] (hf : IsPairAdmissiblePolynomial V T f q) (hV : IsOpen V)
    (hT : 0 < T) :
    IsPairAdmissiblePolynomial V T (fun p τ => p.2 • deriv (fun t => f (p.1, t) τ) p.2) q := by
  obtain ⟨K, g, hg, h⟩ := hf.exists_fderiv hV
  refine of_fintype (n := fun j : Fin (K + 1) => (j : ℕ))
    (fun j => (hg j).fderiv_radial hV hT) fun a ha t ht τ => ?_
  have h1 : HasFDerivAt (fun s => f (a, s) τ) _ t :=
    HasFDerivAt.comp (g := fun p => f p τ) (f := fun s => (a, s)) t
      (h a ha t ht τ).1.hasFDerivAt (hasFDerivAt_prodMk_right a t)
  simp_rw [smul_comm _ t, ← Finset.smul_sum]
  rw [← (h a ha t ht τ).2, h1.hasDerivAt.deriv]
  simp

end IsPairAdmissiblePolynomial

/-! ### The reduced derivatives of a pair -/

section Pair

variable {m : ℕ} {D d : ℝ} {V : Set (Config m × Config 1)}

/-- The exponent of `u` in the phase is an analytic function of the angles. -/
lemma pairPhaseResidue_analyticAt (D d : ℝ) {a : Config m × Config 1} (ha : a ∈ pairNonparallel m) :
    AnalyticAt ℝ (pairPhaseResidue D d) a := by
  have h1 (t : ℝ) :
      AnalyticAt ℝ (fun b : Config m × Config 1 => pairCrossNormalizedJoint (b, t)) a :=
    AnalyticAt.comp (f := fun b : Config m × Config 1 => (b, t))
      (pairCrossNormalizedJoint_analyticAt (pairNonparallel_domain ha t))
      (analyticAt_id.prod analyticAt_const)
  exact ((h1 _).sub (h1 _)).div_const

lemma pairPhaseResidue_contDiffOn (D d : ℝ) (hV : V ⊆ pairNonparallel m) :
    ContDiffOn ℝ ∞ (pairPhaseResidue D d) V := fun _ ha =>
  (pairPhaseResidue_analyticAt D d (hV ha)).contDiffAt.contDiffWithinAt

namespace IsPairAdmissiblePolynomial

variable {f : (Config m × Config 1) × ℝ → ℝ → ℂ} {q : ℤ}

/-- The derivative in the angles of `u ^ κ • f`, divided by `u ^ κ`, is admissible. -/
theorem reducedAngular (hf : IsPairAdmissiblePolynomial V (d / D) f q) (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m) (hD : 0 < D) (hd : 0 < d) (v : Config m × Config 1) :
    IsPairAdmissiblePolynomial V (d / D) (pairReducedAngular D d f v) q := by
  have hT : 0 < d / D := div_pos hd hD
  have h1 : IsPairAdmissibleRatio V (d / D)
      (fun p : (Config m × Config 1) × ℝ => fderiv ℝ (pairPhaseResidue D d) p.1 v) 0 :=
    .of_contDiffOn hV hT (((pairPhaseResidue_contDiffOn D d hV').fderiv_of_isOpen hV
      (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have h2 := (of_ratio (h1.smul (.log_one_sub hT))).smul hf
  rw [add_zero, zero_add] at h2
  refine ((hf.fderiv_angular hV hT v).add h2).congr fun a _ t _ τ => ?_
  rw [pairReducedAngular, smul_eq_mul, div_div_eq_mul_div, mul_comm t D]

/-- The derivative `t ∂ₜ` of `u ^ κ • f`, divided by `u ^ κ`, is admissible. -/
theorem reducedRatio (hf : IsPairAdmissiblePolynomial V (d / D) f q) (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m) (hD : 0 < D) (hd : 0 < d) :
    IsPairAdmissiblePolynomial V (d / D) (pairReducedRatio D d f) q := by
  have hT : 0 < d / D := div_pos hd hD
  have h1 : IsPairAdmissibleRatio V (d / D)
      (fun p : (Config m × Config 1) × ℝ => pairPhaseResidue D d p.1) 0 :=
    .of_contDiffOn hV hT (pairPhaseResidue_contDiffOn D d hV')
  have h2 : IsPairAdmissibleRatio V (d / D)
      (fun p : (Config m × Config 1) × ℝ => (1 - p.2 / (d / D))⁻¹ + -1) 0 :=
    (IsPairAdmissibleRatio.inv_one_sub hT).add (.of_analyticAt hT fun _ _ _ _ => analyticAt_const)
  have h3 := (of_ratio ((h2.smul h1).const_smul (-1))).smul hf
  rw [add_zero, zero_add] at h3
  refine ((hf.deriv_radial hV hT).add h3).congr fun a _ t ht τ => ?_
  have h4 : d / D - t ≠ 0 := (sub_pos.2 ht.2).ne'
  rw [pairReducedRatio, sub_eq_add_neg, ← neg_smul]
  congr 2
  simp only [smul_eq_mul]
  generalize d / D = T at *
  field_simp
  ring

end IsPairAdmissiblePolynomial

end Pair

end MolecularGround
