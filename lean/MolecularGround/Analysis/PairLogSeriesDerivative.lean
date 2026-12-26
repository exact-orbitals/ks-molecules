module

public import MolecularGround.Analysis.PairAdmissibleLocal
public import MolecularGround.Analysis.PairLaurentShiftWellDefined

/-!
# The derivative of a logarithmic series in its parameters

Let `g (a, s)` be a Laurent section at `s = 0`, and for each `a` let it be the sum of a convergent
series `∑ sⁿ (log s)ᵏ b n k a`, where the radius may depend on `a`. Then the coefficients are smooth
functions of `a`, and a derivative in `a` acts on the series term by term.
-/

open Filter Topology Set Metric
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For each `a` in `V` the function `g (a, s)` is the sum of the series `∑ sⁿ (log s)ᵏ b n k a` for
small positive `s`. -/
def HasLogSeries (V : Set E) (g : E × ℝ → ℂ) (K : ℕ) (b : ℕ → ℕ → E → ℂ) : Prop :=
  ∀ a ∈ V, (∀ n k, K < k → b n k a = 0) ∧ (∃ C ≥ 0, ∃ B > 0, ∀ n k, ‖b n k a‖ ≤ C * B ^ n) ∧
    ∃ R > 0, ∀ s, 0 < s → s < R →
      HasSum (fun n => s ^ n • ∑ k ∈ Finset.range (K + 1), Real.log s ^ k • b n k a) (g (a, s))

/-- The derivative of a Taylor coefficient in the parameters. -/
lemma fderiv_complexRadialTaylor {h : E × ℝ → ℂ} {a : E} (hh : AnalyticAt ℝ h (a, 0)) (n : ℕ)
    (v : E) : fderiv ℝ (complexRadialTaylor h n) a v =
      complexRadialTaylor (fun p => fderiv ℝ h p (v, 0)) n a := by
  obtain ⟨r, hr, h1⟩ := hh.exists_ball_analyticOnNhd
  have hx : (a, (0 : ℝ)) ∈ ball (a, (0 : ℝ)) r := mem_ball_self hr
  have key (L : ℂ →L[ℝ] ℝ) :
      HasFDerivAt (fun b : E => radialTaylorCoeff ((0 : E), 1) (fun p => L (h p)) n (b, 0))
        ((fderiv ℝ (radialTaylorCoeff ((0 : E), 1) (fun p => L (h p)) n) (a, 0)).comp
          (ContinuousLinearMap.inl ℝ E ℝ)) a ∧
      fderiv ℝ (radialTaylorCoeff ((0 : E), 1) (fun p => L (h p)) n) (a, 0) (v, 0) =
        radialTaylorCoeff ((0 : E), 1) (fun p => L (fderiv ℝ h p (v, 0))) n (a, 0) := by
    have h2 : ∀ x ∈ ball (a, (0 : ℝ)) r, AnalyticAt ℝ (fun p => L (h p)) x := fun x hx =>
      (L.analyticAt _).comp (h1 x hx)
    refine ⟨?_, ?_⟩
    · exact HasFDerivAt.comp (g := radialTaylorCoeff ((0 : E), 1) (fun p => L (h p)) n)
        (f := fun b : E => (b, (0 : ℝ))) a
        (radialTaylorCoeff_analyticAt isOpen_ball h2 hx _ n).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_left a 0)
    · have h3 := directionalWord_radialTaylorCoeff isOpen_ball h2 [((v, 0) : E × ℝ)]
        ((0 : E), 1) n hx
      refine h3.trans ?_
      unfold radialTaylorCoeff
      congr 1
      refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
      have h4 : Tendsto (fun t : ℝ => (a, (0 : ℝ)) + t • ((0 : E), (1 : ℝ))) (𝓝 0)
          (𝓝 (a, 0)) := by
        have : Continuous fun t : ℝ => (a, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [h4.eventually (isOpen_ball.mem_nhds hx)] with t ht
      have h5 := (L.hasFDerivAt.comp _ (h1 _ ht).differentiableAt.hasFDerivAt).fderiv
      change fderiv ℝ (L ∘ h) _ (v, 0) = _
      rw [h5]
      rfl
  obtain ⟨h2, h3⟩ := key Complex.reCLM
  obtain ⟨h4, h5⟩ := key Complex.imCLM
  have h6 := (Complex.ofRealCLM.hasFDerivAt.comp a h2).add
    ((Complex.ofRealCLM.hasFDerivAt.comp a h4).mul_const Complex.I)
  have h7 : HasFDerivAt (complexRadialTaylor h n) _ a := h6
  rw [h7.fderiv, complexRadialTaylor]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h3 h5
  rw [← h3, ← h5]
  simp [mul_comm]

namespace JointLaurentSection

variable {a₀ : E}

/-- The part of the derivative with the derivatives of the smooth factors. -/
def angularDeriv (G : JointLaurentSection E ℂ a₀) (v : E) : JointLaurentSection E ℂ a₀ :=
  { G with
    angular := fun j a => fderiv ℝ (G.angular j) a v
    angular_smooth := fun j =>
      ((G.angular_smooth j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const }

/-- The part of the derivative with the derivatives of the analytic factors. -/
def analyticDeriv (G : JointLaurentSection E ℂ a₀) (v : E) : JointLaurentSection E ℂ a₀ :=
  { G with
    analytic := fun j p => fderiv ℝ (G.analytic j) p (v, 0)
    analytic_at := fun j => analyticAt_fderiv_apply (G.analytic_at j) _ }

lemma fderiv_extractCoeff (G : JointLaurentSection E ℂ a₀) (q : ℤ) (n k : ℕ) (v : E) :
    fderiv ℝ (G.extractCoeff q n k) a₀ v =
      (G.angularDeriv v).extractCoeff q n k a₀ + (G.analyticDeriv v).extractCoeff q n k a₀ := by
  have h1 (j : Fin G.size) : HasFDerivAt (fun a => if G.logPower j = k ∧ (G.power j - q).toNat ≤ n
      then G.angular j a • complexRadialTaylor (G.analytic j) (n - (G.power j - q).toNat) a else 0)
      (if G.logPower j = k ∧ (G.power j - q).toNat ≤ n then
        G.angular j a₀ • fderiv ℝ (complexRadialTaylor (G.analytic j)
          (n - (G.power j - q).toNat)) a₀ + (fderiv ℝ (G.angular j) a₀).smulRight
          (complexRadialTaylor (G.analytic j) (n - (G.power j - q).toNat) a₀) else 0) a₀ := by
    split_ifs
    · exact ((G.angular_smooth j).differentiableAt (by simp)).hasFDerivAt.smul
        ((complexRadialTaylor_smooth (G.analytic_at j) _).differentiableAt (by simp)).hasFDerivAt
    · exact hasFDerivAt_const _ _
  have h2 : HasFDerivAt (G.extractCoeff q n k) _ a₀ := HasFDerivAt.fun_sum fun j _ => h1 j
  rw [h2.fderiv, sum_apply]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans Finset.sum_add_distrib
  change _ = (if G.logPower j = k ∧ (G.power j - q).toNat ≤ n then fderiv ℝ (G.angular j) a₀ v •
      complexRadialTaylor (G.analytic j) (n - (G.power j - q).toNat) a₀ else 0) +
    if G.logPower j = k ∧ (G.power j - q).toNat ≤ n then G.angular j a₀ •
      complexRadialTaylor (fun p => fderiv ℝ (G.analytic j) p (v, 0))
        (n - (G.power j - q).toNat) a₀ else 0
  split_ifs
  · rw [← fderiv_complexRadialTaylor (G.analytic_at j)]
    simp [add_comm]
  · simp

end JointLaurentSection

/-- A sum that starts at `N` in place of zero. -/
lemma hasSum_shift_log {e b : ℕ → ℕ → ℂ} {N K L : ℕ} (hKL : K ≤ L)
    (he : ∀ n k, e n k = if N ≤ n then b (n - N) k else 0) (hb : ∀ n k, K < k → b n k = 0)
    {s : ℝ} {z : ℂ} :
    HasSum (fun n : ℕ => ∑ k ∈ Finset.range (L + 1),
        (s ^ (-(N : ℤ) + (n : ℤ)) * Real.log s ^ k) • e n k) z ↔
      HasSum (fun n => s ^ n • ∑ k ∈ Finset.range (K + 1), Real.log s ^ k • b n k) z := by
  rw [← hasSum_nat_add_iff' N, Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun k _ => by
    rw [he, ite_eq_right (by simpa using hn), smul_zero], sub_zero]
  refine iff_of_eq (congrArg (HasSum · z) (funext fun n => ?_))
  rw [Finset.smul_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hKL))
    fun k _ hk => by
      rw [he, ite_eq_left (Nat.le_add_left _ _), hb _ _ (by simpa using hk), smul_zero]]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel, smul_smul]
  congr 2
  rw [← zpow_natCast]
  congr 1
  push_cast
  ring

/-- Near `a₀` the coefficients of the series are those of the Laurent section. -/
lemma HasLogSeries.eventually_extractCoeff {V : Set E} (hV : IsOpen V) {g : E × ℝ → ℂ} {K : ℕ}
    {b : ℕ → ℕ → E → ℂ} (hb : HasLogSeries V g K b) {a₀ : E} (ha₀ : a₀ ∈ V)
    (G : JointLaurentSection E ℂ a₀) {N : ℕ} (hN : ∀ j, -(N : ℤ) ≤ G.power j) {δ : ℝ} (hδ : 0 < δ)
    (hG : ∀ a s, ‖a - a₀‖ < δ → 0 < s → s < δ → g (a, s) = G.eval a s) :
    ∀ᶠ a in 𝓝 a₀, ∀ n k,
      G.extractCoeff (-N) n k a = if N ≤ n then b (n - N) k a else 0 := by
  have h1 : ∀ᶠ a : E in 𝓝 a₀, ∀ j, AnalyticAt ℝ (G.analytic j) (a, 0) :=
    eventually_all.2 fun j => (continuous_id.prodMk continuous_const).continuousAt.eventually
      (G.analytic_at j).eventually_analyticAt
  filter_upwards [h1, hV.mem_nhds ha₀, ball_mem_nhds a₀ hδ] with a ha haV had n k
  obtain ⟨h2, ⟨C, hC, B, hB, h3⟩, R, hR, h4⟩ := hb a haV
  let F : LaurentLogSeries ℂ :=
    { lower := -N
      logDegree := K
      coeff := fun n k => if N ≤ n then b (n - N) k a else 0
      log_zero := fun n k hk => by simp [h2 _ k hk]
      geometric := by
        refine ⟨C, hC, max 1 B, by positivity, fun n k => ?_⟩
        split_ifs with h
        · refine (h3 _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
          exact (pow_le_pow_left₀ hB.le (le_max_right 1 B) _).trans
            (pow_le_pow_right₀ (le_max_left 1 B) (Nat.sub_le _ _))
        · rw [norm_zero]
          positivity }
  obtain ⟨r, hr, h5⟩ := G.extractSeries_eval (-N) a ha hN
  refine (G.extractSeries (-N) a ha).coeff_eq_of_eventually_eval_eq F rfl ?_ n k
  obtain ⟨C', hC', B', hB', h6⟩ := F.geometric
  filter_upwards [Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT hR,
    Ioo_mem_nhdsGT (inv_pos.2 hB')] with s hs hs' hs'' hs3
  rw [h5 s hs.1 hs.2, ← hG a s (by simpa [dist_eq_norm] using had) hs'.1 hs'.2]
  have h7 := F.hasSum_term hC' hB' hs.1
    (by rw [← lt_inv_mul_iff₀ hB', mul_one]; exact hs3.2) h6
  exact ((hasSum_shift_log le_rfl (fun _ _ => rfl) h2).1 h7).unique (h4 s hs''.1 hs''.2)
    |>.symm

/-- A derivative in the parameters acts on the series term by term. -/
theorem HasLogSeries.fderiv_apply {V : Set E} (hV : IsOpen V) {g : E × ℝ → ℂ} {K : ℕ}
    {b : ℕ → ℕ → E → ℂ} (hb : HasLogSeries V g K b) {q : ℤ}
    (hg : ∀ a ∈ V, IsSmoothLaurentSectionAt g a q) :
    (∀ a ∈ V, ∀ n k, ContDiffAt ℝ ∞ (b n k) a) ∧
      ∀ v, HasLogSeries V (fun p => fderiv ℝ g p (v, 0)) K
        fun n k a => fderiv ℝ (b n k) a v := by
  have h1 (a₀ : E) (ha₀ : a₀ ∈ V) : ∃ (N : ℕ) (G : JointLaurentSection E ℂ a₀),
      (∀ j, -(N : ℤ) ≤ G.power j) ∧
      (∀ᶠ p in 𝓝[{p : E × ℝ | 0 < p.2}] (a₀, 0), g p = G.eval p.1 p.2) ∧
      ∀ᶠ a in 𝓝 a₀, ∀ n k, G.extractCoeff (-N) n k a = if N ≤ n then b (n - N) k a else 0 := by
    obtain ⟨G, hG, h2⟩ := (hg a₀ ha₀).mono (r := -((-q).toNat : ℤ)) (by omega)
    have h3 : IsSmoothLaurentSectionAt g a₀ (-((-q).toNat : ℤ)) := ⟨G, hG, h2⟩
    obtain ⟨δ, hδ, h2⟩ := h2
    refine ⟨_, G, hG, ?_, hb.eventually_extractCoeff hV ha₀ G hG hδ h2⟩
    filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds (ball_mem_nhds a₀ hδ) (Iio_mem_nhds hδ)),
      self_mem_nhdsWithin] with p hp hp0
    exact h2 p.1 p.2 (by simpa [dist_eq_norm] using hp.1) hp0 hp.2
  have h2 (a₀ : E) (ha₀ : a₀ ∈ V) (N : ℕ) (G : JointLaurentSection E ℂ a₀)
      (hG : ∀ᶠ a in 𝓝 a₀, ∀ n k,
        G.extractCoeff (-N) n k a = if N ≤ n then b (n - N) k a else 0) (n k : ℕ) :
      b n k =ᶠ[𝓝 a₀] G.extractCoeff (-N) (n + N) k := by
    filter_upwards [hG] with a ha
    rw [ha, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]
  refine ⟨fun a₀ ha₀ n k => ?_, fun v a₀ ha₀ => ?_⟩
  · obtain ⟨N, G, -, -, h3⟩ := h1 a₀ ha₀
    exact (G.extractCoeff_smooth _ _ _).congr_of_eventuallyEq (h2 a₀ ha₀ N G h3 n k)
  obtain ⟨N, G, hG, h3, h4⟩ := h1 a₀ ha₀
  let G₁ := G.angularDeriv v
  let G₂ := G.analyticDeriv v
  have hK (n k : ℕ) (hk : K < k) : fderiv ℝ (b n k) a₀ v = 0 := by
    have h5 : b n k =ᶠ[𝓝 a₀] fun _ => 0 := by
      filter_upwards [hV.mem_nhds ha₀] with a ha using (hb a ha).1 n k hk
    rw [h5.fderiv_eq]
    simp
  -- the coefficients of the derivative of the section
  have h5 (n k : ℕ) : G₁.extractCoeff (-N) n k a₀ + G₂.extractCoeff (-N) n k a₀ =
      if N ≤ n then fderiv ℝ (b (n - N) k) a₀ v else 0 := by
    rw [← G.fderiv_extractCoeff]
    split_ifs with h
    · rw [(h2 a₀ ha₀ N G h4 (n - N) k).fderiv_eq, Nat.sub_add_cancel h]
    · have h6 : G.extractCoeff (-N) n k =ᶠ[𝓝 a₀] fun _ => 0 := by
        filter_upwards [h4] with a ha
        rw [ha, ite_eq_right h]
      rw [h6.fderiv_eq]
      simp
  obtain ⟨C₁, hC₁, B₁, hB₁, h6⟩ := G₁.extractCoeff_geometric (-N) a₀ G₁.analytic_at
  obtain ⟨C₂, hC₂, B₂, hB₂, h7⟩ := G₂.extractCoeff_geometric (-N) a₀ G₂.analytic_at
  refine ⟨hK, ⟨C₁ * max B₁ B₂ ^ N + C₂ * max B₁ B₂ ^ N, by positivity, max B₁ B₂, by positivity,
    fun n k => ?_⟩, ?_⟩
  · have h8 := h5 (n + N) k
    rw [ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel] at h8
    refine (congrArg norm h8.symm).trans_le ((norm_add_le _ _).trans ?_)
    have h9 := (h6 (n + N) k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hB₁.le (le_max_left B₁ B₂) _) hC₁)
    have h10 := (h7 (n + N) k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hB₂.le (le_max_right B₁ B₂) _) hC₂)
    rw [pow_add] at h9 h10
    linarith
  · let F₁ := G₁.extractSeries (-N) a₀ G₁.analytic_at
    let F₂ := G₂.extractSeries (-N) a₀ G₂.analytic_at
    obtain ⟨r₁, hr₁, h8⟩ := G₁.extractSeries_eval (-N) a₀ G₁.analytic_at hG
    obtain ⟨r₂, hr₂, h9⟩ := G₂.extractSeries_eval (-N) a₀ G₂.analytic_at hG
    have h10 : Tendsto (fun s : ℝ => (a₀, s)) (𝓝[>] 0) (𝓝[{p : E × ℝ | 0 < p.2}] (a₀, 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.prodMk continuous_id).tendsto' 0 _ rfl).mono_left
        nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
    have h11 := h10.eventually (IsSmoothLaurentSectionAt.eventually_fderiv G h3)
    let L := max K G.extractLogDegree
    suffices h12 : ∀ᶠ s : ℝ in 𝓝[>] 0, HasSum (fun n => s ^ n • ∑ k ∈ Finset.range (K + 1),
        Real.log s ^ k • fderiv ℝ (b n k) a₀ v) (fderiv ℝ g (a₀, s) (v, 0)) by
      obtain ⟨R, hR, h13⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h12
      exact ⟨R, hR, fun s hs hs' => h13 ⟨hs, hs'⟩⟩
    filter_upwards [h11, Ioo_mem_nhdsGT hr₁, Ioo_mem_nhdsGT hr₂,
      Ioo_mem_nhdsGT (inv_pos.2 hB₁), Ioo_mem_nhdsGT (inv_pos.2 hB₂)]
      with s hs hs₁ hs₂ hs₃ hs₄
    refine (hasSum_shift_log (le_max_left K G.extractLogDegree) h5 hK).1 ?_
    have h13 := F₁.hasSum_term hC₁ hB₁ hs₁.1
      (by rw [← lt_inv_mul_iff₀ hB₁, mul_one]; exact hs₃.2) h6
    have h14 := F₂.hasSum_term hC₂ hB₂ hs₁.1
      (by rw [← lt_inv_mul_iff₀ hB₂, mul_one]; exact hs₄.2) h7
    convert h13.add h14 using 1
    · funext n
      rw [F₁.term_pad L (le_max_right _ _), F₂.term_pad L (le_max_right _ _),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => smul_add _ _ _
    · rw [h8 s hs₁.1 hs₁.2, h9 s hs₂.1 hs₂.2, hs.2]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans Finset.sum_add_distrib
      simp only [zero_mul, mul_zero, zero_smul, add_zero]
      rfl

/-- The value and the first two derivatives in a direction `v` are sums of the series of the
values and derivatives, for small `s`. -/
theorem HasLogSeries.eventually_hasSum {V : Set E} (hV : IsOpen V) {g : E × ℝ → ℂ} {K : ℕ}
    {b : ℕ → ℕ → E → ℂ} (hb : HasLogSeries V g K b) {q : ℤ}
    (hg : ∀ a ∈ V, IsSmoothLaurentSectionAt g a q) {a : E} (ha : a ∈ V) (v : E) :
    let φ : ℕ → ℝ → E → ℂ := fun n s c => ∑ k ∈ Finset.range (K + 1), Real.log s ^ k • b n k c
    ∀ᶠ s : ℝ in 𝓝[>] 0, HasSum (fun n => s ^ n • φ n s a) (g (a, s)) ∧
      HasSum (fun n => s ^ n • fderiv ℝ (φ n s) a v) (fderiv ℝ (fun c => g (c, s)) a v) ∧
      HasSum (fun n => s ^ n • fderiv ℝ (fun c => fderiv ℝ (φ n s) c v) a v)
        (fderiv ℝ (fun c => fderiv ℝ (fun c => g (c, s)) c v) a v) := by
  intro φ
  have key {g : E × ℝ → ℂ} {b : ℕ → ℕ → E → ℂ} (hb : HasLogSeries V g K b) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, HasSum (fun n => s ^ n • ∑ k ∈ Finset.range (K + 1),
        Real.log s ^ k • b n k a) (g (a, s)) := by
    obtain ⟨R, hR, h⟩ := (hb a ha).2.2
    exact mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨R, hR, fun s hs => h s hs.1 hs.2⟩
  have hd {g : E × ℝ → ℂ} (hg : IsSmoothLaurentSectionAt g a q) : ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ᶠ c in 𝓝 a, fderiv ℝ (fun c => g (c, s)) c v = fderiv ℝ g (c, s) (v, 0) := by
    obtain ⟨G, -, he⟩ := isSmoothLaurentSectionAt_iff.1 hg
    have h1 := IsSmoothLaurentSectionAt.eventually_fderiv G he
    rw [show {p : E × ℝ | 0 < p.2} = univ ×ˢ Ioi 0 by ext; simp, nhdsWithin_prod_eq,
      nhdsWithin_univ, prod_comm, eventually_map] at h1
    filter_upwards [h1.curry] with s hs
    filter_upwards [hs] with c hc
    have h2 : HasFDerivAt (fun c => g (c, s)) _ c := hc.1.hasFDerivAt.comp (g := g)
      (f := fun c => (c, s)) c ((hasFDerivAt_id c).prodMk (hasFDerivAt_const s c))
    rw [h2.fderiv]
    rfl
  have hs {b : ℕ → ℕ → E → ℂ} (hb : ∀ a ∈ V, ∀ n k, ContDiffAt ℝ ∞ (b n k) a) (n : ℕ) (s : ℝ)
      {c : E} (hc : c ∈ V) : fderiv ℝ (fun c => ∑ k ∈ Finset.range (K + 1),
        Real.log s ^ k • b n k c) c v =
          ∑ k ∈ Finset.range (K + 1), Real.log s ^ k • fderiv ℝ (b n k) c v := by
    have h1 (k : ℕ) := (hb c hc n k).differentiableAt (by simp)
    rw [fderiv_fun_sum (A := fun k c => Real.log s ^ k • b n k c)
      fun k _ => (h1 k).fun_const_smul _,
      sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [fderiv_fun_const_smul (h1 k), smul_apply]
  obtain ⟨h1, h2⟩ := hb.fderiv_apply hV hg
  have hg' (a : E) (ha : a ∈ V) := (hg a ha).fderiv_angular v
  obtain ⟨h3, h4⟩ := (h2 v).fderiv_apply hV hg'
  filter_upwards [key hb, key (h2 v), key (h4 v), hd (hg a ha), hd (hg' a ha)]
    with s e0 e1 e2 e3 e4
  refine ⟨e0, ?_, ?_⟩
  · simpa only [φ, hs h1 _ s ha, e3.self_of_nhds] using e1
  · have h5 (n : ℕ) : (fun c => fderiv ℝ (φ n s) c v) =ᶠ[𝓝 a] _ :=
      Filter.mem_of_superset (hV.mem_nhds ha) fun c hc => hs h1 n s hc
    have h6 : (fun c => fderiv ℝ (fun c => g (c, s)) c v) =ᶠ[𝓝 a] _ := e3
    rw [h6.fderiv_eq, e4.self_of_nhds]
    simpa only [(h5 _).fderiv_eq, hs h3 _ s ha] using e2

/-- The value and the first two derivatives of a finite linear combination. -/
lemma fderiv_linear_combination {ι : Type*} [Fintype ι] {φ : ι → E → ℂ} {ψ : E → ℂ} {z : ι → ℂ}
    {a : E} (h : ψ =ᶠ[𝓝 a] fun c => ∑ i, z i * φ i c) (hφ : ∀ i, ContDiffAt ℝ ∞ (φ i) a) (v : E) :
    ψ a = ∑ i, z i * φ i a ∧ fderiv ℝ ψ a v = ∑ i, z i * fderiv ℝ (φ i) a v ∧
      fderiv ℝ (fun c => fderiv ℝ ψ c v) a v =
        ∑ i, z i * fderiv ℝ (fun c => fderiv ℝ (φ i) c v) a v := by
  have key {φ : ι → E → ℂ} {ψ : E → ℂ} {a : E} (h : ψ =ᶠ[𝓝 a] fun c => ∑ i, z i * φ i c)
      (hφ : ∀ i, DifferentiableAt ℝ (φ i) a) :
      fderiv ℝ ψ a v = ∑ i, z i * fderiv ℝ (φ i) a v := by
    rw [h.fderiv_eq, fderiv_fun_sum fun i _ => (hφ i).const_mul _, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [fderiv_const_mul (hφ i)]; rfl
  refine ⟨h.self_of_nhds, key h fun i => (hφ i).differentiableAt (by simp), key ?_ fun i =>
    (((hφ i).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)⟩
  have h1 : ∀ᶠ c in 𝓝 a, ∀ i, DifferentiableAt ℝ (φ i) c :=
    eventually_all.2 fun i => (((hφ i).of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun _ hc => hc.differentiableAt (by simp)
  filter_upwards [h.eventually_nhds, h1] with c hc hc' using key hc hc'

end MolecularGround
