module

public import MolecularGround.Proofs.KernelEstimate
public import MolecularGround.Analysis.ExteriorEstimate
public import MolecularGround.Analysis.TagExponent

/-!
# The first coefficient of a formal solution

On a cone where the expansions of lower grade vanish, the first coefficient of a formal solution
that does not vanish has the order zero. It is free of logarithms and is a localized solution for
the electrons that stay.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Laplacian InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {m q : ℕ}

/-! ## Values of a regular coefficient -/

section Values

variable {F : LogCoefficient m q} {𝒞 : Set (Config m)}

lemma IsWeightedH2.zero (w : ℝ) : IsWeightedH2 w (fun _ : Config q => (0 : ℂ)) := by
  refine ⟨by simp, fun _ _ => 0, fun _ => 0, ⟨⟨MemLp.zero', fun _ => MemLp.zero',
    fun η hη i => by simp⟩, MemLp.zero', fun η hη => by simp⟩, by simp⟩

lemma IsWeightedH2.add {w : ℝ} {f g : Config q → ℂ} (hf : IsWeightedH2 w f)
    (hg : IsWeightedH2 w g) : IsWeightedH2 w fun y => f y + g y := by
  obtain ⟨h1, df, lf, h2, h3⟩ := hf
  obtain ⟨h1', dg, lg, h2', h3'⟩ := hg
  refine ⟨?_, _, _, h2.add h2', ?_⟩
  · exact (h1.add h1').ae_eq (ae_of_all _ fun y => (smul_add _ _ _).symm)
  · exact (h3.add h3').ae_eq (ae_of_all _ fun y => (smul_add _ _ _).symm)

lemma IsWeightedH2.const_mul {w : ℝ} {f : Config q → ℂ} (hf : IsWeightedH2 w f) (c : ℂ) :
    IsWeightedH2 w fun y => c * f y := by
  obtain ⟨h1, df, lf, h2, h3⟩ := hf
  refine ⟨?_, _, _, h2.clm (ContinuousLinearMap.mul ℝ ℂ c), ?_⟩
  · exact (h1.const_mul c).ae_eq (ae_of_all _ fun y => mul_smul_comm _ _ _)
  · exact (h3.const_mul c).ae_eq (ae_of_all _ fun y => mul_smul_comm _ _ _)

lemma IsWeightedH2.sum {w : ℝ} {κ : Type*} (s : Finset κ) {f : κ → Config q → ℂ}
    (hf : ∀ j ∈ s, IsWeightedH2 w (f j)) : IsWeightedH2 w fun y => ∑ j ∈ s, f j y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsWeightedH2.zero w
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

namespace LogCoefficient

/-- The factor of the function `space j` in the value. -/
def factor (F : LogCoefficient m q) (l : ℝ) (X : Config m) (j : Fin F.size) : ℂ :=
  ∑ p : Fin (F.logDegree + 1), (l ^ (p : ℕ) : ℝ) • F.coeff j p X

/-- The derivative of the value in `l`. -/
def derivValue (F : LogCoefficient m q) (l : ℝ) (X : Config m) (y : Config q) : ℂ :=
  ∑ j, (∑ p : Fin (F.logDegree + 1), ((p : ℝ) * l ^ ((p : ℕ) - 1)) • F.coeff j p X) * F.space j y

lemma value_eq (l : ℝ) (X : Config m) (y : Config q) :
    F.value l X y = ∑ j, F.factor l X j * F.space j y := by
  simp only [value, factor, Finset.sum_mul]

lemma hasDerivAt_value (l : ℝ) (X : Config m) (y : Config q) :
    HasDerivAt (fun l => F.value l X y) (F.derivValue l X y) l := by
  simp only [value_eq, factor, derivValue]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.mul_const ?_ _
  exact HasDerivAt.fun_sum fun (p : Fin (F.logDegree + 1)) _ =>
    (hasDerivAt_pow (p : ℕ) l).smul_const (F.coeff j p X)

/-- If all values vanish almost everywhere, then almost everywhere all values vanish. -/
lemma ae_forall_eq_zero {𝒟 : Set (ℝ × Config m)}
    (h : ∀ a ∈ 𝒟, F.value a.1 a.2 =ᵐ[volume] 0) : ∀ᵐ y, ∀ a ∈ 𝒟, F.value a.1 a.2 y = 0 := by
  let V : Submodule ℂ (Fin F.size → ℂ) :=
    Submodule.span ℂ ((fun a : ℝ × Config m => F.factor a.1 a.2) '' 𝒟)
  let Z : Submodule ℂ (Fin F.size → ℂ) :=
    { carrier := {c | ∀ᵐ y, ∑ j, c j * F.space j y = 0}
      zero_mem' := by simp
      add_mem' := fun {c c'} hc hc' => by
        change ∀ᵐ y, _ = _
        filter_upwards [hc, hc'] with y h1 h2
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
      smul_mem' := fun r c hc => by
        change ∀ᵐ y, _ = _
        filter_upwards [hc] with y h1
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1, mul_zero] }
  have hVZ : V ≤ Z := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    change ∀ᵐ y, _ = _
    filter_upwards [h a ha] with y hy
    rw [← value_eq]
    exact hy
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian V : V.FG)
  have h1 : ∀ᵐ y, ∀ c ∈ s, ∑ j, c j * F.space j y = 0 :=
    (Finset.eventually_all s).2 fun c hc => hVZ (hs ▸ Submodule.subset_span hc)
  filter_upwards [h1] with y hy a ha
  have h2 : F.factor a.1 a.2 ∈ Submodule.span ℂ (s : Set (Fin F.size → ℂ)) := by
    rw [hs]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  rw [value_eq]
  refine Submodule.span_induction (p := fun c _ => ∑ j, c j * F.space j y = 0) hy (by simp)
    (fun c c' _ _ hc hc' => ?_) (fun r c _ hc => ?_) h2
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc, hc', add_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc, mul_zero]

lemma IsRegular.isWeightedH2 (hF : F.IsRegular 𝒞) : ∃ w > 0, ∀ l X,
    IsWeightedH2 w (F.value l X) ∧ IsWeightedH2 w (F.derivValue l X) := by
  obtain ⟨w, hw, h⟩ := hF.weight
  refine ⟨w, hw, fun l X => ⟨?_, IsWeightedH2.sum _ fun j _ => (h j).const_mul _⟩⟩
  rw [funext (value_eq l X)]
  exact IsWeightedH2.sum _ fun j _ => (h j).const_mul _

/-- The terms of the series are smooth in `X`. -/
lemma IsRegular.contDiffOn_seriesTerm (hF : F.IsRegular 𝒞) {γ : Config m → ℝ}
    (hγ : IsConeExponent 𝒞 γ) (p : ℤ) (l : ℝ) (y : Config q) :
    ContDiffOn ℝ ∞ (seriesTerm γ p (fun l X => F.value l X y) l) 𝒞 := by
  have h1 : ∀ X ∈ 𝒞, ‖X‖ ≠ 0 := fun X hX => norm_ne_zero_iff.2 (hγ.cone.ne_zero X hX)
  have h2 : ContDiffOn ℝ ∞ (fun X : Config m => l + Real.log ‖X‖) 𝒞 :=
    contDiffOn_const.add hγ.cone.contDiffOn_log_norm
  change ContDiffOn ℝ ∞ (fun X => (Real.exp (-(l * γ X)) * ‖X‖ ^ (p - γ X)) •
    F.value (l + Real.log ‖X‖) X y) 𝒞
  have h3 : ContDiffOn ℝ ∞ (fun X => Real.exp (-(l * γ X)) * ‖X‖ ^ (p - γ X)) 𝒞 :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hγ.smooth).neg).mul
      (hγ.cone.contDiffOn_norm.rpow (contDiffOn_const.sub hγ.smooth) h1)
  refine h3.smul ?_
  · simp only [value_eq, factor]
    refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ contDiffOn_const
    exact ContDiffOn.sum fun p _ => (h2.pow (p : ℕ)).smul (hF.smooth j p)

/-- The factor of `lᵖ` in the value. -/
def part (F : LogCoefficient m q) (X : Config m) (p : Fin (F.logDegree + 1)) (y : Config q) : ℂ :=
  ∑ j, F.coeff j p X * F.space j y

lemma value_eq_sum_part (l : ℝ) (X : Config m) (y : Config q) :
    F.value l X y = ∑ p : Fin (F.logDegree + 1), (l ^ (p : ℕ) : ℝ) • F.part X p y := by
  simp only [value, part, Finset.smul_sum, smul_mul_assoc]
  exact Finset.sum_comm

lemma derivValue_eq_sum_part (l : ℝ) (X : Config m) (y : Config q) :
    F.derivValue l X y =
      ∑ p : Fin (F.logDegree + 1), ((p : ℕ) * l ^ ((p : ℕ) - 1) : ℝ) • F.part X p y := by
  simp only [derivValue, part, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

lemma IsRegular.memLp_part (hF : F.IsRegular 𝒞) (X : Config m) (p : Fin (F.logDegree + 1)) :
    MemLp (F.part X p) 2 volume := by
  obtain ⟨w, hw, h⟩ := hF.weight
  obtain ⟨-, _, _, h1, -⟩ := IsWeightedH2.sum Finset.univ fun j _ => (h j).const_mul (F.coeff j p X)
  exact h1.hasH1Gradient.memLp

lemma IsRegular.mono (hF : F.IsRegular 𝒞) {𝒞' : Set (Config m)} (h : 𝒞' ⊆ 𝒞) :
    F.IsRegular 𝒞' where
  smooth j p := (hF.smooth j p).mono h
  homogeneous j p t ht X hX := hF.homogeneous j p t ht X (h hX)
  weight := hF.weight

lemma IsRegular.value_smul (hF : F.IsRegular 𝒞) {t : ℝ} (ht : 0 < t) (l : ℝ) {X : Config m}
    (hX : X ∈ 𝒞) (y : Config q) : F.value l (t • X) y = F.value l X y := by
  simp only [value, hF.homogeneous _ _ t ht X hX]

lemma IsZeroOn.ae_forall (h : F.IsZeroOn 𝒞) : ∀ᵐ y, ∀ l, ∀ X ∈ 𝒞, F.value l X y = 0 := by
  filter_upwards [ae_forall_eq_zero (F := F) (𝒟 := Set.univ ×ˢ 𝒞) fun a ha => h a.1 a.2 ha.2]
    with y hy l X hX using hy (l, X) ⟨trivial, hX⟩

end LogCoefficient

end Values

/-! ## The first coefficient -/

/-- A polynomial that solves `p f + f' = 0` vanishes, or `p = 0` and it is constant. -/
lemma polynomial_ode {N : ℕ} (c : Fin N → ℝ) {p : ℝ}
    (h : ∀ l : ℝ, p * ∑ j : Fin N, l ^ (j : ℕ) * c j +
      ∑ j : Fin N, ((j : ℕ) * l ^ ((j : ℕ) - 1)) * c j = 0) :
    (p ≠ 0 → ∀ l : ℝ, ∑ j : Fin N, l ^ (j : ℕ) * c j = 0) ∧
      (p = 0 → ∀ l l' : ℝ, ∑ j : Fin N, l ^ (j : ℕ) * c j = ∑ j : Fin N, l' ^ (j : ℕ) * c j) := by
  let P : Polynomial ℝ := ∑ j : Fin N, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have h1 : ∀ l, P.eval l = ∑ j : Fin N, l ^ (j : ℕ) * c j := fun l => by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : ∀ l, P.derivative.eval l = ∑ j : Fin N, ((j : ℕ) * l ^ ((j : ℕ) - 1)) * c j :=
    fun l => by
      simp only [P, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h3 : Polynomial.C p * P + P.derivative = 0 := Polynomial.funext fun l => by
    simp [h1, h2, h]
  refine ⟨fun hp l => ?_, fun hp l l' => ?_⟩
  · have h4 : P = 0 := by
      by_contra h5
      have h6 := Polynomial.degree_derivative_lt h5
      have h7 : P.derivative = -(Polynomial.C p * P) := by rwa [eq_neg_iff_add_eq_zero, add_comm]
      rw [h7, Polynomial.degree_neg, Polynomial.degree_C_mul hp] at h6
      exact lt_irrefl _ h6
    rw [← h1, h4, Polynomial.eval_zero]
  · rw [hp, Polynomial.C_0, zero_mul, zero_add] at h3
    rw [← h1, ← h1, Polynomial.eq_C_of_derivative_eq_zero h3, Polynomial.eval_C,
      Polynomial.eval_C]

variable {mol : Molecule} {D L : ℝ} {𝒞 𝒞' : Set (Config m)} {ι : Type} {grade : ι → ℕ}
  {lower : ι → Finset ι} {S : ι → ι → ℕ → Config m → Config q → ℂ} {F : ι → ℕ → LogCoefficient m q}

/-- A function that is `(H_q - L) v` in the weak sense is orthogonal to the localized solutions. -/
lemma IsLocalizedSolution.integral_inner_eq_zero {φ v f : Config q → ℂ}
    {dv : Fin q × Fin 3 → Config q → ℂ} (hφ : IsLocalizedSolution mol L φ)
    (hv : HasH1Gradient v dv) (hf : MemLp f 2 volume)
    (h : ∀ η : Config q → ℝ, IsTest η →
      ∫ y, (mol.hamiltonian η y - L * η y) • v y = ∫ y, η y • f y) :
    ∫ y, ⟪φ y, f y⟫_ℝ = 0 := by
  obtain ⟨g, hg⟩ := hφ.exists_isH2Solution
  have h3 := integral_inner_shifted (mol := mol) (L := L) (hv.hasH2Laplacian_of_shifted hf h) hg
  simp only [shifted_eq_zero, inner_zero_left, integral_zero, shifted_of_equation] at h3
  exact h3.symm

/-- The part of order `p` of the operator only depends on the function near `X`. -/
lemma tagOperator_eq_zero {p : ℕ} {y : Fin q → R3} {f : Config m → ℂ} {X : Config m}
    (h : f =ᶠ[𝓝 X] fun _ => 0) : mol.tagOperator D p y f X = 0 := by
  have h1 : fderiv ℝ f X = 0 := by
    rw [h.fderiv_eq]
    simp
  have h2 : Δ f X = 0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]
    simp [InnerProductSpace.laplacian_const]
  simp [Molecule.tagOperator, h1, h2, h.eq_of_nhds]

/-- One order of the equation: if the coefficients before `J` vanish, and those up to `J` in the
sources, then the one of order `J` is a localized solution, and it solves an equation in `l`. -/
lemma SolvesFormally.first (h : SolvesFormally mol q D L 𝒞 grade lower S F) (hD : 0 < D)
    (hm : 1 ≤ m) (hF : ∀ i s, (F i s).IsRegular 𝒞) (h𝒞 : IsDirectionCone 𝒞') (hsub : 𝒞' ⊆ 𝒞)
    (i : ι) {J : ℕ} (hi : ∀ i' ∈ lower i, ∀ s ≤ J, (F i' s).IsZeroOn 𝒞')
    (hJ : ∀ s < J, (F i s).IsZeroOn 𝒞') {X : Config m} (hX : X ∈ 𝒞') (l : ℝ) :
    IsLocalizedSolution mol L ((F i J).value l X) ∧
      ∀ φ, IsLocalizedSolution mol L φ →
        ∫ y, ⟪φ y, (((grade i : ℤ) - (J : ℤ) : ℤ) : ℝ) • (F i J).value l X y +
          (F i J).derivValue l X y⟫_ℝ = 0 := by
  have hγ := isConeExponent_tagExponent mol q D h𝒞 hm
  have hr : 0 < ‖X‖ := norm_pos_iff.2 (hγ.cone.ne_zero X hX)
  have zero1 : ∀ᵐ y, ∀ s < J, ∀ l, ∀ X ∈ 𝒞', (F i s).value l X y = 0 :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun hs => (hJ s hs).ae_forall
  have zero2 : ∀ᵐ y, ∀ i' ∈ lower i, ∀ s ≤ J, ∀ l, ∀ X ∈ 𝒞', (F i' s).value l X y = 0 :=
    (Finset.eventually_all _).2 fun i' hi' => ae_all_iff.2 fun s => ae_all_iff.2 fun hs =>
      (hi i' hi' s hs).ae_forall
  have hl : l - Real.log ‖X‖ + Real.log ‖X‖ = l := sub_add_cancel _ _
  let γ : Config m → ℝ := tagExponent mol q D
  let c (s : ℕ) : ℝ := Real.exp (-((l - Real.log ‖X‖) * γ X)) *
    ‖X‖ ^ ((((grade i : ℤ) - (s : ℤ) : ℤ) : ℝ) - γ X)
  have hc : ∀ s, 0 < c s := fun s => mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)
  let term (i : ι) (s : ℕ) (y : Config q) : Config m → ℂ :=
    seriesTerm γ (grade i - s) (fun l X => (F i s).value l X y) (l - Real.log ‖X‖)
  have hterm : ∀ s y, term i s y X = c s • (F i s).value l X y := fun s y => by
    simp only [term, seriesTerm, hl, c]
  -- The terms before the order `J` and the sources vanish.
  have hop : ∀ᵐ y, ∀ s < J, ∀ p, mol.tagOperator D p (pos y) (term i s y) X = 0 := by
    filter_upwards [zero1] with y hy s hs p
    refine tagOperator_eq_zero ?_
    filter_upwards [h𝒞.isOpen.mem_nhds hX] with X' hX'
    simp only [term, seriesTerm, hy s hs _ X' hX', smul_zero]
  have hsource : ∀ᵐ y, ∀ J' ≤ J + 1, ∑ i' ∈ lower i, ∑ k ∈ Finset.range (grade i - grade i'),
      (if grade i ≤ grade i' + J' + k then
        S i i' k X y * term i' (grade i' + J' + k - grade i) y X else 0) = 0 := by
    filter_upwards [zero2] with y hy J' hJ'
    refine Finset.sum_eq_zero fun i' hi' => Finset.sum_eq_zero fun k hk => ?_
    have h1 : grade i' + J' + k - grade i ≤ J := by
      have := Finset.mem_range.1 hk
      omega
    simp only [term, seriesTerm, hy i' hi' _ h1 _ X hX, smul_zero, mul_zero, ite_self]
  constructor
  · obtain ⟨w, hw, hreg⟩ := (hF i J).isWeightedH2
    obtain ⟨h1, g, lv, h2, -⟩ := (hreg l X).1
    refine ⟨⟨g, h2.hasH1Gradient⟩, fun η hη => ?_, w, hw, h1⟩
    have h3 := h i J (l - Real.log ‖X‖) η hη X (hsub hX)
    have h4 : ∫ y, c J • (mol.hamiltonian η y - L * η y) • (F i J).value l X y = 0 := by
      refine Eq.trans (integral_congr_ae ?_) h3
      filter_upwards [hop, hsource] with y h5 h6
      refine Eq.trans ?_ (congrArg₂ (· + ·) rfl (congrArg (η y • ·) (congrArg₂ (· - ·)
        (Finset.sum_eq_zero fun s hs => h5 s (Finset.mem_range.1 hs) _).symm (h6 J (Nat.le_succ J)).symm)))
      change _ = _ • term i J y X + _
      rw [hterm, sub_zero, smul_zero, add_zero, smul_comm]
    rw [integral_smul] at h4
    exact (smul_eq_zero.1 h4).resolve_left (hc J).ne'
  · intro φ hφ
    obtain ⟨w, -, hreg⟩ := (hF i J).isWeightedH2
    obtain ⟨w₁, -, hreg₁⟩ := (hF i (J + 1)).isWeightedH2
    obtain ⟨-, g, lv, h1, -⟩ := (hreg₁ l X).1
    let p : ℝ := (((grade i : ℤ) - (J : ℤ) : ℤ) : ℝ)
    let G : Config q → ℂ := fun y => p • (F i J).value l X y + (F i J).derivValue l X y
    let κ : ℝ := D / ‖X‖ * c J
    have hκ : 0 < κ := mul_pos (div_pos hD hr) (hc J)
    have hG : MemLp G 2 volume := by
      obtain ⟨-, _, _, h2, -⟩ := (hreg l X).1
      obtain ⟨-, _, _, h3, -⟩ := (hreg l X).2
      exact (h2.hasH1Gradient.memLp.const_smul p).add h3.hasH1Gradient.memLp
    have hop1 : ∀ y, mol.tagOperator D 1 (pos y) (term i J y) X = κ • G y := fun y => by
      have h2 := tagOperator_one_seriesTerm (mol := mol) (q := q) (p := (grade i : ℤ) - J)
        (l := l - Real.log ‖X‖) (b := fun l X => (F i J).value l X y)
        (b' := (F i J).derivValue l X y) hD.ne' h𝒞 hm hX
        ((((hF i J).mono hsub).contDiffOn_seriesTerm hγ _ _ y).contDiffAt
          (h𝒞.isOpen.mem_nhds hX) |>.differentiableAt (by simp))
        (fun t ht => ((hF i J).mono hsub).value_smul ht _ hX y)
        (by rw [hl]; exact (F i J).hasDerivAt_value l X y) (pos y)
      rw [hl] at h2
      exact h2
    have h2 : ∀ η : Config q → ℝ, IsTest η →
        ∫ y, (mol.hamiltonian η y - L * η y) • c (J + 1) • (F i (J + 1)).value l X y =
          ∫ y, η y • -(κ • G y) := by
      intro η hη
      have h3 := h i (J + 1) (l - Real.log ‖X‖) η hη X (hsub hX)
      have i1 : Integrable fun y => (mol.hamiltonian η y - L * η y) •
          c (J + 1) • (F i (J + 1)).value l X y :=
        L2Limit.integrable_smul (memLp_hamiltonian hη)
        (h1.hasH1Gradient.memLp.const_smul (c (J + 1)))
      have i2 : Integrable fun y => η y • κ • G y :=
        L2Limit.integrable_smul hη.memLp (hG.const_smul κ)
      have h4 : ∫ y, ((mol.hamiltonian η y - L * η y) • c (J + 1) • (F i (J + 1)).value l X y +
          η y • κ • G y) = 0 := by
        refine Eq.trans (integral_congr_ae ?_) h3
        filter_upwards [hop, hsource] with y h5 h6
        change _ = _ • term i (J + 1) y X + η y • ((∑ s ∈ Finset.range (J + 1),
          mol.tagOperator D (J + 1 - s) (pos y) (term i s y) X) - _)
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun s hs => h5 s (Finset.mem_range.1 hs) _,
          zero_add, Nat.add_sub_cancel_left, hop1, hterm]
        exact congrArg _ (congrArg (η y • ·) ((sub_zero _).symm.trans
          (congrArg (κ • G y - ·) (h6 (J + 1) le_rfl).symm)))
      rw [integral_add i1 i2] at h4
      simp only [smul_neg, integral_neg]
      exact eq_neg_of_add_eq_zero_left h4
    have h3 := hφ.integral_inner_eq_zero (h1.hasH1Gradient.const_smul (c (J + 1)))
      (hG.const_smul κ).neg h2
    simp only [Pi.neg_apply, Pi.smul_apply, inner_neg_right, real_inner_smul_right, integral_neg,
      integral_const_mul, neg_eq_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left hκ.ne'

/-- **The coefficient of one order.** Let the coefficients of `F i` before `J` vanish on the cone
`𝒞'`, and those up to `J` of the expansions that enter its equation. Then the coefficient of order
`J` is a localized solution. It vanishes if `J` is not the order `grade i`, and it is free of
logarithms if `J` is this order. -/
theorem SolvesFormally.coefficient (h : SolvesFormally mol q D L 𝒞 grade lower S F) (hD : 0 < D)
    (hm : 1 ≤ m) (hF : ∀ i s, (F i s).IsRegular 𝒞) (h𝒞 : IsDirectionCone 𝒞') (hsub : 𝒞' ⊆ 𝒞)
    (i : ι) {J : ℕ} (hi : ∀ i' ∈ lower i, ∀ s ≤ J, (F i' s).IsZeroOn 𝒞')
    (hJ : ∀ s < J, (F i s).IsZeroOn 𝒞') {X : Config m} (hX : X ∈ 𝒞') :
    (∀ l, IsLocalizedSolution mol L ((F i J).value l X)) ∧
      (J ≠ grade i → ∀ l, (F i J).value l X =ᵐ[volume] 0) ∧
      (J = grade i → ∀ l, (F i J).value l X =ᵐ[volume] (F i J).value 0 X) := by
  have h1 := fun l => (h.first hD hm hF h𝒞 hsub i hi hJ hX l).1
  -- The inner products with a localized solution are polynomials in `l`.
  refine ⟨h1, ?_⟩
  have h2 : ∀ φ, IsLocalizedSolution mol L φ →
      ((((grade i : ℤ) - (J : ℤ) : ℤ) : ℝ) ≠ 0 → ∀ l, ∫ y, ⟪φ y, (F i J).value l X y⟫_ℝ = 0) ∧
      ((((grade i : ℤ) - (J : ℤ) : ℤ) : ℝ) = 0 → ∀ l l', ∫ y, ⟪φ y, (F i J).value l X y⟫_ℝ =
        ∫ y, ⟪φ y, (F i J).value l' X y⟫_ℝ) := by
    intro φ hφ
    have hφ2 : MemLp φ 2 volume := hφ.memH1.choose_spec.memLp
    have h3 : ∀ a : Fin ((F i J).logDegree + 1) → ℝ,
        ∫ y, ⟪φ y, ∑ p, a p • (F i J).part X p y⟫_ℝ =
          ∑ p, a p * ∫ y, ⟪φ y, (F i J).part X p y⟫_ℝ := fun a => by
      simp only [inner_sum, real_inner_smul_right]
      rw [integral_finsetSum _ fun p _ =>
        (integrable_inner_of_memLp hφ2 ((hF i J).memLp_part X p)).const_mul _]
      simp only [integral_const_mul]
    have h4 : ∀ l, ∫ y, ⟪φ y, (F i J).value l X y⟫_ℝ =
        ∑ p : Fin ((F i J).logDegree + 1), l ^ (p : ℕ) * ∫ y, ⟪φ y, (F i J).part X p y⟫_ℝ :=
      fun l => by
        simp only [LogCoefficient.value_eq_sum_part, h3]
    simp only [h4]
    refine polynomial_ode _ fun l => ?_
    rw [← h4, ← h3, ← (h.first hD hm hF h𝒞 hsub i hi hJ hX l).2 φ hφ, ← integral_const_mul,
      ← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [LogCoefficient.derivValue_eq_sum_part, inner_add_right, real_inner_smul_right]
    · exact (integrable_inner_of_memLp hφ2 (h1 l).memH1.choose_spec.memLp).const_mul _
    · exact integrable_inner_of_memLp hφ2 (memLp_finsetSum _ fun p _ =>
        ((hF i J).memLp_part X p).const_smul ((p : ℕ) * l ^ ((p : ℕ) - 1) : ℝ))
  have h3 : ∀ φ : Config q → ℂ, IsLocalizedSolution mol L φ →
      ∫ y, ⟪φ y, φ y⟫_ℝ = 0 → φ =ᵐ[volume] 0 := by
    intro φ hφ h4
    simp only [real_inner_self_eq_norm_sq] at h4
    have h5 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (hφ.memH1.choose_spec.memLp.integrable_norm_pow two_ne_zero)).1 h4
    exact h5.mono fun y hy => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hy)
  refine ⟨fun hne l => h3 _ (h1 l) ((h2 _ (h1 l)).1 ?_ l), fun heq l => ?_⟩
  · exact Int.cast_ne_zero.2 (sub_ne_zero.2 fun h => hne (Int.ofNat_inj.1 h).symm)
  · have h4 := (h1 l).add ((h1 0).const_mul (-1))
    have h5 := (h2 _ h4).2 (by rw [heq]; simp) l 0
    have h6 := h3 _ h4 (by
      rw [← sub_eq_zero, ← integral_sub (integrable_inner_of_memLp h4.memH1.choose_spec.memLp
        (h1 l).memH1.choose_spec.memLp) (integrable_inner_of_memLp h4.memH1.choose_spec.memLp
        (h1 0).memH1.choose_spec.memLp)] at h5
      refine Eq.trans ?_ h5
      have h6 : ∀ a b : ℂ, ⟪a + -1 * b, a + -1 * b⟫_ℝ = ⟪a + -1 * b, a⟫_ℝ - ⟪a + -1 * b, b⟫_ℝ :=
        fun a b => by rw [← inner_sub_right, neg_one_mul, sub_eq_add_neg]
      exact integral_congr_ae (ae_of_all _ fun y => h6 _ _))
    exact h6.mono fun y hy => by
      have h7 : (F i J).value l X y + -1 * (F i J).value 0 X y = 0 := hy
      linear_combination h7

/-- **The first coefficient.** Let the expansions that enter the equation of `F i` vanish on the
cone `𝒞'`. Then the coefficients of `F i` before the order `grade i` vanish there. The one of this
order is free of logarithms and is a localized solution. If it vanishes, then so do all others. -/
theorem SolvesFormally.leading (h : SolvesFormally mol q D L 𝒞 grade lower S F) (hD : 0 < D)
    (hm : 1 ≤ m) (hF : ∀ i s, (F i s).IsRegular 𝒞) (h𝒞 : IsDirectionCone 𝒞') (hsub : 𝒞' ⊆ 𝒞)
    (i : ι) (hi : ∀ i' ∈ lower i, ∀ s, (F i' s).IsZeroOn 𝒞') :
    (∀ s < grade i, (F i s).IsZeroOn 𝒞') ∧
      (∀ X ∈ 𝒞', IsLocalizedSolution mol L ((F i (grade i)).value 0 X) ∧
        ∀ l, (F i (grade i)).value l X =ᵐ[volume] (F i (grade i)).value 0 X) ∧
      ((F i (grade i)).IsZeroOn 𝒞' → ∀ s, (F i s).IsZeroOn 𝒞') := by
  have h1 : ∀ s < grade i, (F i s).IsZeroOn 𝒞' := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      exact fun hs l X hX => (h.coefficient hD hm hF h𝒞 hsub i (fun i' hi' s _ => hi i' hi' s)
        (fun s' hs' => ih s' hs' (hs'.trans hs)) hX).2.1 hs.ne l
  refine ⟨h1, fun X hX => ?_, fun h0 s => ?_⟩
  · obtain ⟨h2, -, h3⟩ := h.coefficient hD hm hF h𝒞 hsub i (fun i' hi' s _ => hi i' hi' s) h1 hX
    exact ⟨h2 0, h3 rfl⟩
  · induction s using Nat.strong_induction_on with
    | _ s ih =>
      by_cases hs : s = grade i
      · exact hs ▸ h0
      · exact fun l X hX => (h.coefficient hD hm hF h𝒞 hsub i (fun i' hi' s _ => hi i' hi' s)
          ih hX).2.1 hs l

end MolecularGround
