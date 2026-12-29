module

public import MolecularGround.Fractional.Factors
public import MolecularGround.Analysis.EnergyForm
public import MolecularGround.Analysis.VariationProducts

/-!
# Finite-rank changes at variable trace

The finite-rank perturbation changes the trace by the actual captured
inner products. Kinetic support therefore tests number-changing as
well as number-preserving perturbations.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

public section

namespace MolecularGround.Fractional

/-- **Changes of finite rank in a form domain.** If a density matrix with occupied orbitals
`J (e i)` changes by `∑ₖ (|Jαₖ⟩⟨Jβₖ| + |Jβₖ⟩⟨Jαₖ|)`, and the change keeps the bounds `0` and `2`, then the result is a density matrix with occupied orbitals in the range of `J`.
Its density and the sum of the squares of the norms in `V` change as expected. -/
theorem DensityMatrix.exists_densityMatrix_add_form {N : ℝ} (γ : DensityMatrix ℝ N) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (J : V →L[ℝ] Lp ℝ 2 (volume : Measure R3)) (hJ : Function.Injective J) {e : ℕ → V}
    (he : ∀ i, γ.occupation i ≠ 0 → J (e i) =ᵐ[volume] γ.orbital i) {S M : ℝ}
    (hS : HasSum (fun i => γ.occupation i * ‖e i‖ ^ 2) S) {m : ℕ} {α β : Fin m → V}
    (htrace : N + 2 * ∑ k, ⟪J (α k), J (β k)⟫_ℝ = M)
    (hcap : ∀ f, ∑' i, γ.occupation i * ⟪J (e i), f⟫_ℝ ^ 2 +
      2 * ∑ k, ⟪J (α k), f⟫_ℝ * ⟪J (β k), f⟫_ℝ ∈ Set.Icc 0 (2 * ‖f‖ ^ 2)) :
    ∃ (γ' : DensityMatrix ℝ M) (e' : ℕ → V),
      (∀ i, γ'.occupation i ≠ 0 → J (e' i) =ᵐ[volume] γ'.orbital i) ∧
      HasSum (fun i => γ'.occupation i * ‖e' i‖ ^ 2) (S + 2 * ∑ k, ⟪α k, β k⟫_ℝ) ∧
      ∀ σ, γ.HasDensity σ → γ'.HasDensity fun x => σ x + 2 * ∑ k, J (α k) x * J (β k) x := by
  have hn := fun i => Real.sq_sqrt (γ.occupation_nonneg i)
  let p : ℕ → V := fun i => √(γ.occupation i) • e i
  have hp2 : ∀ i, ‖p i‖ ^ 2 = γ.occupation i * ‖e i‖ ^ 2 := fun i => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn]
  have hps : Summable fun i => ‖p i‖ ^ 2 := by simpa only [hp2] using hS.summable
  have hN : ∑' i, ‖J (p i)‖ ^ 2 = N := by
    rw [← γ.trace.tsum_eq]
    refine tsum_congr fun i => ?_
    by_cases hi : γ.occupation i = 0
    · simp [p, hi]
    · have h2 := γ.orthonormal i i hi hi
      rw [ite_eq_left rfl] at h2
      rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn,
        ← real_inner_self_eq_norm_sq, inner_eq_integral_of_ae (he i hi) (he i hi), h2, mul_one]
  obtain ⟨γ', e', h1, h2, h3⟩ := exists_densityMatrix_of_vectors (N := M) J hJ hps
    (α := α) (β := β) (by rwa [hN]) fun f => by
      simpa only [p, map_smul, real_inner_smul_left, mul_pow, hn] using hcap f
  refine ⟨γ', e', h1, ?_, fun σ hσ => ?_⟩
  · have h4 := hasSum_norm_sq_map hps h2 (.id ℝ V)
    simpa only [ContinuousLinearMap.id_apply, hp2, hS.tsum_eq, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (γ'.occupation_nonneg _)] using h4
  · refine h3 σ ?_
    filter_upwards [hσ, ae_all_iff.2 fun i => Lp.coeFn_smul (√(γ.occupation i)) (J (e i)),
      ae_all_iff.2 fun i => ae_all_iff.2 (he i)] with x h4 h5 h6
    refine h4.congr_fun fun i => ?_
    rw [map_smul, h5, Pi.smul_apply, smul_eq_mul, mul_pow, hn]
    by_cases hi : γ.occupation i = 0
    · simp [hi]
    · rw [h6 i hi, Real.norm_eq_abs, sq_abs]

/-- **Changes of finite rank.** If a density matrix changes by `∑ₖ (|aₖ⟩⟨bₖ| + |bₖ⟩⟨aₖ|)` and keeps
the bounds `0` and `2`, then the result is a density matrix with the expected density
and kinetic energy. -/
theorem DensityMatrix.exists_densityMatrix_add {N : ℝ} (γ : DensityMatrix ℝ N) {σ : R3 → ℝ} {T : ℝ}
    (hσ : γ.HasDensity σ) (hT : γ.HasKineticEnergy T)
    {m : ℕ} {a b : Fin m → R3 → ℝ} {ga gb : Fin m → Fin 3 → R3 → ℝ}
    (ha : ∀ k, HasH1Gradient (a k) (ga k)) (hb : ∀ k, HasH1Gradient (b k) (gb k))
    (hcap : ∀ f : R3 → ℝ, MemLp f 2 volume →
      ∑' i, γ.occupation i * (∫ x, γ.orbital i x * f x) ^ 2 +
        2 * ∑ k, (∫ x, a k x * f x) * ∫ x, b k x * f x ∈ Set.Icc 0 (2 * ∫ x, f x ^ 2)) :
    ∃ γ' : DensityMatrix ℝ (N + 2 * ∑ k, ∫ x, a k x * b k x), γ'.HasDensity (fun x => σ x + 2 * ∑ k, a k x * b k x) ∧
      γ'.HasKineticEnergy (T + ∑ k, ∫ x, ∑ i, ga k i x * gb k i x) := by
  obtain ⟨V, _, _, _, J, hJ, hJV, hin, hkin⟩ := exists_kineticSpace
  have h1 : ∀ i, ∃ y : V, γ.occupation i ≠ 0 → J y =ᵐ[volume] γ.orbital i := fun i => by
    by_cases h : γ.occupation i = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨g, hg, -⟩ := id hT
      exact (hJV _ _ (hg i h)).imp fun y hy _ => hy
  choose e he using h1
  choose α hα using fun k => hJV _ _ (ha k)
  choose β hβ using fun k => hJV _ _ (hb k)
  have hL : ∀ {f f' : Lp ℝ 2 (volume : Measure R3)} {k k' : R3 → ℝ}, f =ᵐ[volume] k →
      f' =ᵐ[volume] k' → ⟪f, f'⟫_ℝ = ∫ x, k x * k' x := fun h h' => by
    simpa only [Real.inner_apply] using inner_eq_integral_of_ae (𝕜 := ℝ) h h'
  have hmass :
      N + 2 * ∑ k, ⟪J (α k), J (β k)⟫_ℝ =
      N + 2 * ∑ k, ∫ x, a k x * b k x := by
    congr 2
    exact Finset.sum_congr rfl (fun k _ => hL (hα k) (hβ k))
  obtain ⟨γ', e', he', hS', hd⟩ := γ.exists_densityMatrix_add_form J hJ he ((hkin γ e T he).1 hT)
    (α := α) (β := β) hmass fun f => by
      rw [← real_inner_self_eq_norm_sq, hL .rfl .rfl]
      have h1 : ∀ i, γ.occupation i * ⟪J (e i), f⟫_ℝ ^ 2 =
          γ.occupation i * (∫ x, γ.orbital i x * f x) ^ 2 := fun i => by
        by_cases hi : γ.occupation i = 0
        · simp [hi]
        · rw [hL (he i hi) .rfl]
      simpa only [h1, hL (hα _) .rfl, hL (hβ _) .rfl, ← sq] using hcap f (Lp.memLp f)
  have hD : γ'.HasDensity (fun x => σ x + 2 * ∑ k, a k x * b k x) := by
    filter_upwards [hd σ hσ, ae_all_iff.2 hα, ae_all_iff.2 hβ] with x h1 h2 h3
    simpa only [h2, h3] using h1
  have hK : γ'.HasKineticEnergy (T + ∑ k, ∫ x, ∑ i, ga k i x * gb k i x) := by
    apply (hkin γ' e' _ he').2
    convert hS' using 1
    simp only [fun k => hin (ha k) (hb k) (hα k) (hβ k), Finset.sum_add_distrib]
    ring
  exact ⟨γ', hD, hK⟩

/-- The supporting functional controls any finite-rank trial whose relative
density change belongs to its variation space. -/
theorem finiteRank_support {N T : ℝ} {ρ u : R3 → ℝ}
    {γ : DensityMatrix ℝ N} {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ}
    (h : SupportsKineticEnergy ρ γ T ℓ)
    {m : ℕ} {a b : Fin m → R3 → ℝ} {ga gb : Fin m → Fin 3 → R3 → ℝ}
    (ha : ∀ k, HasH1Gradient (a k) (ga k)) (hb : ∀ k, HasH1Gradient (b k) (gb k))
    {g : Fin 3 → R3 → ℝ} (hu : IsRelativeVariation ρ u g)
    (hdensity : ∀ᵐ x, ρ x * u x = 2 * ∑ k, a k x * b k x)
    (hcap : ∀ f : R3 → ℝ, MemLp f 2 volume →
      ∑' i, γ.occupation i * (∫ x, γ.orbital i x * f x) ^ 2 +
        2 * ∑ k, (∫ x, a k x * f x) * ∫ x, b k x * f x ∈ Set.Icc 0 (2 * ∫ x, f x ^ 2)) :
    ℓ u ≤ ∑ k, ∫ x, ∑ i, ga k i x * gb k i x := by
  obtain ⟨η, hη, hT⟩ := γ.exists_densityMatrix_add h.least.1 h.least.2.1 ha hb hcap
  have hη' : η.HasDensity (fun x => ρ x * (1 + u x)) := by
    filter_upwards [hη, hdensity] with x hx hxu
    have hr : ρ x + 2 * ∑ k, a k x * b k x = ρ x * (1 + u x) := by
      rw [← hxu]
      ring
    exact hr ▸ hx
  have hbound := h.support u g hu _ _ η hη' hT
  linarith

/-- A signed rank-one change gives the corresponding sign of the quadratic
form obtained by subtracting the supporting functional. -/
theorem rankOne_support {N T s : ℝ} {ρ u a : R3 → ℝ}
    {γ : DensityMatrix ℝ N} {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ}
    (h : SupportsKineticEnergy ρ γ T ℓ)
    {ga g : Fin 3 → R3 → ℝ} (ha : HasH1Gradient a ga) (hu : IsRelativeVariation ρ u g)
    (hdensity : ∀ᵐ x, ρ x * u x = a x ^ 2)
    (hcap : ∀ f : R3 → ℝ, MemLp f 2 volume →
      ∑' i, γ.occupation i * (∫ x, γ.orbital i x * f x) ^ 2 +
        s * (∫ x, a x * f x) ^ 2 ∈ Set.Icc 0 (2 * ∫ x, f x ^ 2)) :
    0 ≤ s * ((1 / 2 * ∫ x, ∑ i, ga i x ^ 2) - ℓ u) := by
  have htrial := finiteRank_support (m := 1) h
    (a := fun _ x => (s / 2) * a x) (b := fun _ => a)
    (ga := fun _ i x => (s / 2) * ga i x) (gb := fun _ => ga)
    (fun _ => ha.const_smul (s / 2)) (fun _ => ha) (hu.const_mul s) (by
      filter_upwards [hdensity] with x hx
      rw [Fin.sum_univ_one]
      linear_combination s * hx) (by
      intro f hf
      simp only [Fin.sum_univ_one, mul_assoc, integral_const_mul]
      rw [← mul_assoc 2 (s / 2), show 2 * (s / 2) = s by ring, ← pow_two]
      exact hcap f hf)
  have hgrad : (∫ x, ∑ i, s / 2 * ga i x * ga i x) =
      s / 2 * ∫ x, ∑ i, ga i x ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (∑ i, s / 2 * ga i x * ga i x) = s / 2 * ∑ i, ga i x ^ 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Fin.sum_univ_one, hgrad] at htrial
  rw [show (fun x => s * u x) = s • u from rfl, map_smul, smul_eq_mul] at htrial
  nlinarith

/-- The quadratic form obtained from the supporting functional and its finite-rank
minimality on the square-root-dominated domain. -/
structure IsSupportedEnergyForm {N : ℝ} (ρ : R3 → ℝ) (γ : DensityMatrix ℝ N)
    (ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ) (q : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) →ₗ[ℝ] ℝ) : Prop where
  formula : ∀ a ∈ rootDomain ρ, ∀ b ∈ rootDomain ρ, ∀ ga gb,
    HasH1Gradient a ga → HasH1Gradient b gb →
      q a b = 1 / 2 * (∫ x, ∑ i, ga i x * gb i x) - ℓ fun x => a x * b x / ρ x
  symmetric : ∀ a ∈ rootDomain ρ, ∀ b ∈ rootDomain ρ, q a b = q b a
  minimal : ∀ (m : ℕ) (a b : Fin m → R3 → ℝ),
    (∀ k, a k ∈ rootDomain ρ ∧ b k ∈ rootDomain ρ) →
    (∀ f : R3 → ℝ, MemLp f 2 volume →
      ∑' i, γ.occupation i * (∫ x, γ.orbital i x * f x) ^ 2 +
        2 * ∑ k, (∫ x, a k x * f x) * ∫ x, b k x * f x ∈ Set.Icc 0 (2 * ∫ x, f x ^ 2)) →
    0 ≤ ∑ k, q (a k) (b k)

/-- No capped finite-rank change lowers the supported form, including changes of trace. -/
theorem exists_supportedEnergyForm {N T : ℝ} {ρ : R3 → ℝ} {γ : DensityMatrix ℝ N}
    {ℓ : (R3 → ℝ) →ₗ[ℝ] ℝ}
    (hc : Continuous ρ) (hp : ∀ x, 0 < ρ x) {ds : Fin 3 → R3 → ℝ}
    (hs : HasH1Gradient (fun x => √(ρ x)) ds)
    (support : SupportsKineticEnergy ρ γ T ℓ) :
    ∃ q, IsSupportedEnergyForm ρ γ ℓ q := by
  obtain ⟨q, hq⟩ := exists_energyForm ρ ℓ
  refine ⟨q, hq, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨⟨ga, hga⟩, _⟩ := id ha
    obtain ⟨⟨gb, hgb⟩, _⟩ := id hb
    rw [hq a ha b hb _ _ hga hgb, hq b hb a ha _ _ hgb hga]
    simp only [mul_comm]
  · intro m a b hab hcap
    choose ga hga using fun k => (hab k).1.1
    choose gb hgb using fun k => (hab k).2.1
    choose A hA using fun k => (hab k).1.2
    choose B hB using fun k => (hab k).2.2
    choose gv hgv using fun k => exists_isRelativeVariation_mul_div hs hc.sqrt
      (fun x => Real.sqrt_pos.2 (hp x)) (fun x => Real.sq_sqrt (hp x).le)
      (hga k) (hgb k) (C := max (A k) (B k))
      ((hA k).mono fun x hx => hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp x).le))
      ((hB k).mono fun x hx => hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp x).le))
    have hu := (IsRelativeVariation.sum hc hp Finset.univ fun k _ => hgv k).const_mul 2
    have hdensity : ∀ᵐ x, ρ x * (2 * ∑ k, a k x * b k x / ρ x) =
        2 * ∑ k, a k x * b k x := ae_of_all _ fun x => by
      rw [mul_left_comm, Finset.mul_sum]
      simp only [mul_div_cancel₀ _ (hp x).ne']
    have htest := finiteRank_support support hga hgb hu hdensity hcap
    have hsum : ℓ (fun x => 2 * ∑ k, a k x * b k x / ρ x) =
        2 * ∑ k, ℓ fun x => a k x * b k x / ρ x := by
      rw [← map_sum, ← smul_eq_mul, ← map_smul]
      congr 1
      ext x
      simp
    rw [hsum] at htest
    simp only [hq _ (hab _).1 _ (hab _).2 _ _ (hga _) (hgb _)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith

end MolecularGround.Fractional
