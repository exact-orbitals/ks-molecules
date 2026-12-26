module
public import MolecularGround.Analysis.PairTagExpansion

/-!
# The higher tags on admissible functions

An admissible function `f` stands for the physical coefficient `u ^ κ • f`, with `u = 1 - D t / d`
and `κ = pairPhaseResidue D d`. The tags below are the operators `normalizedHigherTag`, applied to
this coefficient as a function of the inner variable at fixed outer variable and fixed outer log,
or the other way round. They keep the class and the least power of the ratio, they respect the
expansion at ratio zero, and together they give the source of the next order.
-/

open Filter Topology MeasureTheory
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

variable {m q : ℕ}

/-- The physical coefficient at the inner variable `Y`. The outer variable and its log are fixed,
so the ratio is `t ‖Y‖ / ‖U‖`. -/
def pairInnerPath (D d : ℝ) (f : (Config m × Config 1) × ℝ → ℝ → ℂ)
    (p : (Config m × Config 1) × ℝ) (τ : ℝ) (Y : Config 1) : ℂ :=
  let s := p.2 * (‖Y‖ / ‖p.1.2‖)
  Real.exp (pairPhaseResidue D d (p.1.1, Y) * Real.log (1 - D * s / d)) •
    f ((p.1.1, Y), s) (pairCharacteristicOuterLog D d τ p.2 + Real.log (1 - D * s / d))

/-- The physical coefficient at the outer variable `Y`. The inner variable and its log are fixed,
so the ratio is `t ‖X‖ / ‖Y‖`. -/
def pairOuterPath (D d : ℝ) (f : (Config m × Config 1) × ℝ → ℝ → ℂ)
    (p : (Config m × Config 1) × ℝ) (τ : ℝ) (Y : Config m) : ℂ :=
  let s := p.2 * (‖p.1.1‖ / ‖Y‖)
  Real.exp (pairPhaseResidue D d (Y, p.1.2) * Real.log (1 - D * s / d)) •
    f ((Y, p.1.2), s) (pairCharacteristicOuterLog D d τ p.2 + Real.log (‖Y‖ / ‖p.1.1‖) +
      Real.log (1 - D * s / d))

/-- The tag of order `h` in the inner variable, on an admissible function. -/
def pairInnerTag (mol : Molecule) (D d : ℝ) (h : ℕ) (y : Fin q → R3) (γ : Config 1 → ℝ) (j : ℤ)
    (f : (Config m × Config 1) × ℝ → ℝ → ℂ) (p : (Config m × Config 1) × ℝ) (τ : ℝ) : ℂ :=
  Real.exp (-(pairPhaseResidue D d p.1 * Real.log (1 - D * p.2 / d))) •
    normalizedHigherTag mol h y γ j (pairCharacteristicInnerLog D d τ p.2)
      (fun _ Y => pairInnerPath D d f p τ Y) p.1.2

/-- The tag of order `h` in the outer variable, on an admissible function. -/
def pairOuterTag (mol : Molecule) (D d : ℝ) (h : ℕ) (y : Fin q → R3) (γ : Config m → ℝ) (j : ℤ)
    (f : (Config m × Config 1) × ℝ → ℝ → ℂ) (p : (Config m × Config 1) × ℝ) (τ : ℝ) : ℂ :=
  Real.exp (-(pairPhaseResidue D d p.1 * Real.log (1 - D * p.2 / d))) •
    normalizedHigherTag mol h y γ j (pairCharacteristicOuterLog D d τ p.2)
      (fun _ Y => pairOuterPath D d f p τ Y) p.1.1

/-- A function of the ratio, the free log and the position `y` of the electron that stays is a
finite sum of admissible functions times functions of `y` of polynomial growth. -/
def IsPairAdmissibleSplit (V : Set (Config m × Config 1)) (T : ℝ)
    (f : Config q → (Config m × Config 1) × ℝ → ℝ → ℂ) (l : ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → Config q → ℂ)
    (F : ι → (Config m × Config 1) × ℝ → ℝ → ℂ),
    (∀ i, Continuous (g i) ∧ ∃ (A : ℝ) (r : ℕ), ∀ y, ‖g i y‖ ≤ A * (1 + ‖y‖) ^ r) ∧
    (∀ i, IsPairAdmissiblePolynomial V T (F i) l) ∧
    ∀ y, ∀ a ∈ V, ∀ t ∈ Set.Ioo 0 T, ∀ τ, f y (a, t) τ = ∑ i, g i y * F i (a, t) τ

/-! ### The two slices -/

lemma pairInnerPath_eq {D d : ℝ} {f : (Config m × Config 1) × ℝ → ℝ → ℂ} {a : Config m × Config 1}
    (ha : a ∈ pairNonparallel m) (t τ : ℝ) : pairInnerPath D d f (a, t) τ =
      fun Y => pairPath D d f (t * (‖a.1‖ / ‖a.2‖))
        (pairCharacteristicOuterLog D d τ t - Real.log ‖a.1‖) (a.1, Y) := by
  funext Y
  have h1 := norm_ne_zero_iff.2 ha.1
  have h2 := norm_ne_zero_iff.2 ha.2.1
  simp only [pairInnerPath, pairPath, sub_add_cancel]
  rw [show t * (‖a.1‖ / ‖a.2‖) * (‖Y‖ / ‖a.1‖) = t * (‖Y‖ / ‖a.2‖) by field_simp]

lemma pairOuterPath_eq {D d : ℝ} {f : (Config m × Config 1) × ℝ → ℝ → ℂ} {a : Config m × Config 1}
    (ha : a ∈ pairNonparallel m) (t τ : ℝ) {Y : Config m} (hY : Y ≠ 0) :
    pairOuterPath D d f (a, t) τ Y = pairPath D d f (t * (‖a.1‖ / ‖a.2‖))
        (pairCharacteristicOuterLog D d τ t - Real.log ‖a.1‖) (Y, a.2) := by
  have h1 := norm_ne_zero_iff.2 ha.1
  have h2 := norm_ne_zero_iff.2 ha.2.1
  have h3 := norm_ne_zero_iff.2 hY
  simp only [pairOuterPath, pairPath]
  rw [show t * (‖a.1‖ / ‖a.2‖) * (‖a.2‖ / ‖Y‖) = t * (‖a.1‖ / ‖Y‖) by field_simp,
    Real.log_div h3 h1]
  congr 2
  ring

lemma one_le_of_mem_pairNonparallel {a : Config m × Config 1} (ha : a ∈ pairNonparallel m) :
    1 ≤ m := by
  by_contra hm
  obtain rfl : m = 0 := by omega
  exact ha.1 (Subsingleton.elim _ _)

lemma hasFDerivAt_mk_right (a : Config m × Config 1) (Y : Config 1) :
    HasFDerivAt (fun Y => (a.1, Y)) (ContinuousLinearMap.inr ℝ (Config m) (Config 1)) Y :=
  hasFDerivAt_prodMk_right a.1 Y

lemma hasFDerivAt_mk_left (a : Config m × Config 1) (Y : Config m) :
    HasFDerivAt (fun Y => (Y, a.2)) (ContinuousLinearMap.inl ℝ (Config m) (Config 1)) Y :=
  hasFDerivAt_prodMk_left Y a.2

lemma isPairAdmissiblePolynomial_outerLog {D d : ℝ} (hT : 0 < d / D)
    (V : Set (Config m × Config 1)) : IsPairAdmissiblePolynomial V (d / D)
      (fun p τ => pairCharacteristicOuterLog D d τ p.2) 0 :=
  ((IsPairAdmissiblePolynomial.tau hT).add (.of_ratio
    ((IsPairAdmissibleRatio.log_one_sub hT).const_smul (-1)))).congr fun _ _ t _ τ => by
      simp only [pairCharacteristicOuterLog, div_div_eq_mul_div, mul_comm t D, smul_eq_mul]
      ring

lemma isPairAdmissiblePolynomial_innerLog {D d : ℝ} (hT : 0 < d / D)
    (V : Set (Config m × Config 1)) : IsPairAdmissiblePolynomial V (d / D)
      (fun p τ => pairCharacteristicInnerLog D d τ p.2) 0 :=
  (isPairAdmissiblePolynomial_outerLog hT V).add (.of_ratio (.log_ratio hT))

/-- The multipole of an admissible function is a finite sum of products. -/
lemma IsPairAdmissibleSplit.of_tagMultipole {k : ℕ} {C : Set (Config k)} (hC : IsDirectionCone C)
    {T : ℝ} (hT : 0 < T) {V : Set (Config m × Config 1)} (hV : IsOpen V)
    (Q : Config m × Config 1 →L[ℝ] Config k) (hVC : ∀ a ∈ V, Q a ∈ C) (mol : Molecule) {h : ℕ}
    (hh : h ≠ 0) {f S : (Config m × Config 1) × ℝ → ℝ → ℂ} {l : ℤ}
    (hf : IsPairAdmissiblePolynomial V T f l) (hS : IsPairAdmissiblePolynomial V T S l)
    {F : Config q → (Config m × Config 1) × ℝ → ℝ → ℂ}
    (hF : ∀ y, ∀ a ∈ V, ∀ t ∈ Set.Ioo 0 T, ∀ τ,
      F y (a, t) τ = mol.tagMultipole h (Q a) (pos y) • f (a, t) τ + S (a, t) τ) :
    IsPairAdmissibleSplit V T F l := by
  obtain ⟨ν, _, u, g, hu, hg, he⟩ := IsSplit.tagMultipole (q := q) mol hC hh
  refine ⟨ν ⊕ Unit, inferInstance, Sum.elim g fun _ _ => 1,
    Sum.elim (fun i p τ => u i (Q p.1) • f p τ) fun _ => S, ?_, ?_, fun y a ha t ht τ => ?_⟩
  · rintro (i | i)
    · exact hg i
    · exact ⟨continuous_const, 1, 0, fun y => by simp⟩
  · rintro (i | i)
    · exact (zero_add l) ▸ (IsPairAdmissiblePolynomial.of_ratio (.of_contDiffOn hV hT
        ((hu i).1.comp Q.contDiff.contDiffOn hVC))).smul hf
    · exact hS
  · have he' : (mol.tagMultipole h (Q a) (pos y) : ℂ) = _ := he _ (hVC a ha) y
    rw [hF y a ha t ht τ, Complex.real_smul, he', Fintype.sum_sum_type,
      Finset.sum_mul]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, one_mul,
      Complex.real_smul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by ring)

section Class

variable {mol : Molecule} {D d : ℝ} {V : Set (Config m × Config 1)}
  {f : (Config m × Config 1) × ℝ → ℝ → ℂ} {l : ℤ}

theorem IsPairAdmissiblePolynomial.comp_unit (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hu : ∀ a ∈ V, (pairUnit a.1, pairUnit a.2) ∈ V)
    (hf : IsPairAdmissiblePolynomial V (d / D) f l) :
    IsPairAdmissiblePolynomial V (d / D)
      (fun p => f ((pairUnit p.1.1, pairUnit p.1.2), p.2)) l :=
  hf.comp_analyticAt (η := fun a => (pairUnit a.1, pairUnit a.2)) (fun _ ha =>
    ((pairUnit_analyticAt _ (hV' ha).1).comp_of_eq analyticAt_fst rfl).prod
      ((pairUnit_analyticAt _ (hV' ha).2.1).comp_of_eq analyticAt_snd rfl)) hu

theorem IsPairAdmissiblePolynomial.innerTag (hD : 0 < D) (hd : 0 < d) (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m) {γ : Config 1 → ℝ} (hγ : ContDiffOn ℝ ∞ γ {0}ᶜ)
    {h : ℕ} (hh : 2 ≤ h) (j : ℤ) (hf : IsPairAdmissiblePolynomial V (d / D) f l) :
    IsPairAdmissibleSplit V (d / D)
      (fun y : Config q => pairInnerTag mol D d h (pos y) γ j f) l := by
  obtain ⟨S, hS, hf'⟩ := hf.exists_sliceTag isOpenCone_compl_zero hD hd hV hV'
    (ContinuousLinearMap.snd ℝ _ _) _ (fun a ha => (hV' ha).2.1) hasFDerivAt_mk_right
    (fun a => contDiff_const.prodMk contDiff_id) (fun _ => rfl) hγ mol h j
    (isPairAdmissiblePolynomial_innerLog (div_pos hd hD) V)
  refine .of_tagMultipole isDirectionCone_single (div_pos hd hD) hV
    (ContinuousLinearMap.snd ℝ _ _) (fun a ha => (hV' ha).2.1) mol (h := h - 1) (by omega) hf hS
    fun y a ha t ht τ => ?_
  rw [← hf' (pos y) a ha t ht τ]
  simp only [pairInnerTag, pairInnerPath_eq (hV' ha)]
  rfl

theorem IsPairAdmissiblePolynomial.outerTag {C : Set (Config m)} (hC : IsDirectionCone C)
    (hD : 0 < D) (hd : 0 < d) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hVC : ∀ a ∈ V, a.1 ∈ C) {γ : Config m → ℝ} (hγ : ContDiffOn ℝ ∞ γ C)
    {h : ℕ} (hh : 2 ≤ h) (j : ℤ) (hf : IsPairAdmissiblePolynomial V (d / D) f l) :
    IsPairAdmissibleSplit V (d / D)
      (fun y : Config q => pairOuterTag mol D d h (pos y) γ j f) l := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨Empty, inferInstance, nofun, nofun, nofun, nofun, nofun⟩
  have hm : 1 ≤ m := one_le_of_mem_pairNonparallel (hV' ha)
  clear! a
  obtain ⟨S, hS, hf'⟩ := hf.exists_sliceTag (hC.isOpenCone hm) hD hd hV hV'
    (ContinuousLinearMap.fst ℝ _ _) _ hVC hasFDerivAt_mk_left
    (fun a => contDiff_id.prodMk contDiff_const) (fun _ => rfl) hγ mol h j
    (isPairAdmissiblePolynomial_outerLog (div_pos hd hD) V)
  refine .of_tagMultipole hC (div_pos hd hD) hV
    (ContinuousLinearMap.fst ℝ _ _) hVC mol (h := h - 1) (by omega) hf hS
    fun y a ha t ht τ => ?_
  rw [← hf' (pos y) a ha t ht τ, pairOuterTag]
  congr 1
  refine normalizedHigherTag_congr ?_ mol h _ γ j _
  filter_upwards [isOpen_compl_singleton.mem_nhds (hV' ha).1] with Y hY
  exact pairOuterPath_eq (hV' ha) t τ hY

variable {c : ℕ → Config m × Config 1 → PairLogPolynomial}

/-- The inner tag acts on the expansion term by term. No bound that is uniform in the angles is
assumed: it follows from the class. -/
theorem HasPairExpansion.innerTag (hD : 0 < D) (hd : 0 < d) (hV : IsOpen V)
    (hV' : V ⊆ pairNonparallel m) {γ : Config 1 → ℝ} (hγ : ContDiffOn ℝ ∞ γ {0}ᶜ)
    {h : ℕ} (hh : 2 ≤ h) (j : ℤ) (hf : IsPairAdmissiblePolynomial V (d / D) f l)
    (hc : HasPairExpansion V D d f c) {a : Config m × Config 1} (ha : a ∈ V) (ha' : ‖a.2‖ = 1) :
    ∃ R > 0, ∀ t, 0 < t → t < R → ∀ τ (y : Fin q → R3),
      HasSum (fun n : ℕ => (t ^ n : ℝ) •
          normalizedHigherTag mol h y γ (n + j) (pairCharacteristicInnerLog D d τ t)
            (fun r Y => pairLogEval r (pairCharacteristicOuterLog D d τ t) (c n (a.1, Y))) a.2)
        (Real.exp (pairPhaseResidue D d a * Real.log (1 - D * t / d)) •
          pairInnerTag mol D d h y γ j f (a, t) τ) := by
  have hx := norm_pos_iff.2 (hV' ha).1
  obtain ⟨R, hR, h1⟩ := hc.sliceTag hf hV hV' hD hd isOpenCone_compl_zero hγ
    (hasFDerivAt_mk_right a) (contDiff_const.prodMk contDiff_id) (fun Y hY => (hV' hY).2.1)
    (X := a.2) ha ha' mol h j (fun n => n) (fun t τ => pairCharacteristicInnerLog D d τ t)
    (fun n t τ r Y => pairLogEval r (pairCharacteristicOuterLog D d τ t) (c n (a.1, Y)))
    fun n t τ ht Y hY => by
      have h2 : Real.log (t * ‖a.1‖) = Real.log t + Real.log ‖a.1‖ := Real.log_mul ht.ne' hx.ne'
      simp only [pairPathTerm, ha', div_one, h2, pairCharacteristicInnerLog, zpow_natCast,
        sub_add_cancel, smul_smul, ← mul_pow]
      congr 2
      · field_simp
      · ring
  refine ⟨R, hR, fun t ht htR τ y => ?_⟩
  rw [pairInnerTag, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
    pairInnerPath_eq (hV' ha)]
  simpa only [add_comm j] using h1 t ht htR τ y

/-- The outer tag acts on the expansion term by term. -/
theorem HasPairExpansion.outerTag {C : Set (Config m)} (hC : IsDirectionCone C)
    (hD : 0 < D) (hd : 0 < d) (hV : IsOpen V) (hV' : V ⊆ pairNonparallel m)
    (hVC : ∀ a ∈ V, a.1 ∈ C) {γ : Config m → ℝ} (hγ : ContDiffOn ℝ ∞ γ C)
    {h : ℕ} (hh : 2 ≤ h) (j : ℤ) (hf : IsPairAdmissiblePolynomial V (d / D) f l)
    (hc : HasPairExpansion V D d f c) {a : Config m × Config 1} (ha : a ∈ V) (ha' : ‖a.1‖ = 1) :
    ∃ R > 0, ∀ t, 0 < t → t < R → ∀ τ (y : Fin q → R3),
      HasSum (fun n : ℕ => (t ^ n : ℝ) •
          normalizedHigherTag mol h y γ (j - n) (pairCharacteristicOuterLog D d τ t)
            (fun r Y => pairLogEval (pairCharacteristicInnerLog D d τ t) r (c n (Y, a.2))) a.1)
        (Real.exp (pairPhaseResidue D d a * Real.log (1 - D * t / d)) •
          pairOuterTag mol D d h y γ j f (a, t) τ) := by
  have hu := norm_pos_iff.2 (hV' ha).2.1
  obtain ⟨R, hR, h1⟩ := hc.sliceTag hf hV hV' hD hd
    (hC.isOpenCone (one_le_of_mem_pairNonparallel (hV' ha))) hγ
    (hasFDerivAt_mk_left a) (contDiff_id.prodMk contDiff_const) (fun Y hY => hVC _ hY)
    (X := a.1) ha ha' mol h j (fun n => -n) (fun t τ => pairCharacteristicOuterLog D d τ t)
    (fun n t τ r Y => pairLogEval (pairCharacteristicInnerLog D d τ t) r (c n (Y, a.2)))
    fun n t τ ht Y hY => by
      have hY' := norm_pos_iff.2 (hV' hY).1
      have h2 : Real.log (t * (1 / ‖a.2‖)) = Real.log t - Real.log ‖a.2‖ := by
        rw [mul_one_div, Real.log_div ht.ne' hu.ne']
      simp only [pairPathTerm, ha', Real.log_one, sub_zero, h2, pairCharacteristicInnerLog,
        zpow_neg, zpow_natCast, smul_smul, ← mul_pow, ← inv_pow]
      congr 2
      · field_simp
      · ring
  refine ⟨R, hR, fun t ht htR τ y => ?_⟩
  rw [pairOuterTag, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [normalizedHigherTag_congr (Filter.mem_of_superset
    (isOpen_compl_singleton.mem_nhds (hV' ha).1) fun Y hY => pairOuterPath_eq (hV' ha) t τ hY)]
  simpa only [sub_eq_add_neg] using h1 t ht htR τ y

end Class

end MolecularGround
