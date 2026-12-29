module

public import MolecularGround.Fractional.SectorReducedSpectral

/-!
# Matching the Fock probes and the natural orbital density

The spectral resolution gives rank-one expectations. Parseval on
region-restricted slots recovers the expected count in every region.
-/

open MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {Γ : FockEnsemble} {N : ℝ} {Y : DensityMatrix ℂ N} {u : R3 → ℂ}

theorem FockEnsemble.IsNaturalMatrix.probe_hasSum (h : Γ.IsNaturalMatrix Y)
    (hΓ : Γ.HasMean N) (hu : MemLp u 2 volume) :
    HasSum (fun i => Y.occupation i * ‖∫ y, inner ℂ (u y) (Y.orbital i y)‖ ^ 2)
      (Γ.rankOneExpectation u).toReal := by
  obtain ⟨ι, b, e, hi, ho, he, hz⟩ := h
  let v := hu.toLp u
  have ht := Complex.reCLM.hasSum ((innerSL ℂ v).hasSum
    (Γ.reducedOperator.hasSum (b.hasSum_repr v)))
  have hv : (inner ℂ v (Γ.reducedOperator v)).re = (Γ.rankOneExpectation u).toReal := by
    unfold v
    rw [Γ.reducedOperator_probe hΓ hu, Complex.ofReal_re]
  rw [← hi.hasSum_iff fun i hi => by simp [hz i hi], ← hv]
  refine ht.congr_fun fun i => ?_
  have hx : inner ℂ v (b i) = ∫ y, inner ℂ (u y) (b i y) :=
    inner_eq_integral_of_ae hu.coeFn_toLp Filter.EventuallyEq.rfl
  simp only [Function.comp_apply, ho, ← hx, Complex.reCLM_apply, innerSL_apply_apply,
    b.repr_apply_apply, map_smul, he, smul_eq_mul]
  rw [← inner_conj_symm (b i) v, mul_left_comm, mul_comm (conj _), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem FockEnsemble.IsNaturalMatrix.rankOneExpectation (h : Γ.IsNaturalMatrix Y)
    (hΓ : Γ.HasMean N) (hu : MemLp u 2 volume) :
    Γ.rankOneExpectation u = ∑' i, ENNReal.ofReal (Y.occupation i) *
      ENNReal.ofReal (‖∫ y, inner ℂ (u y) (Y.orbital i y)‖ ^ 2) := by
  have hs := h.probe_hasSum hΓ hu
  have he := ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (Y.occupation_nonneg i) (sq_nonneg _)) hs.summable
  simp only [hs.tsum_eq, ENNReal.ofReal_toReal (Γ.rankOneExpectation_ne_top hΓ hu),
    ENNReal.ofReal_mul (Y.occupation_nonneg _)] at he
  exact he

variable {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ SpatialL2) {n : ℕ} {A : Set R3}

namespace ReducedProbe

private lemma slot_trace_region {f : Config (n+1) → ℂ} (hf : MemLp f 2 volume)
    (j : Fin (n+1)) (hA : MeasurableSet A) :
    (∑' i, ENNReal.ofReal (∫ z, ‖sliceOverlap (A.indicator (b i)) j f z‖ ^ 2)) =
      ENNReal.ofReal (∫ x, A.indicator (fun _ => (1 : ℝ)) (pos x j) * ‖f x‖ ^ 2) := by
  let B := (fun x : Config (n+1) => pos x j) ⁻¹' A
  have hb : MeasurableSet B := (continuous_pos j).measurable hA
  have h (i) : sliceOverlap (A.indicator (b i)) j f = sliceOverlap (b i) j (B.indicator f) := by
    ext z
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ A <;> simp [Set.indicator, B, pos_sectorSlotJoin, hy]
  simp_rw [h]
  rw [sliceOverlap_trace b (hf.indicator hb.nullMeasurableSet) j]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : pos x j ∈ A <;> simp [Set.indicator, B, hx]

private lemma tsum_sum {α β : Type*} [Fintype β] (a : α → β → ℝ≥0∞) :
    (∑' i, ∑ j, a i j) = ∑ j, ∑' i, a i j :=
  Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)

theorem sectorProbe_trace_region {ψ : Spins n → Config n → ℂ}
    (hψ : ∀ σ, MemLp (ψ σ) 2 volume) (hA : MeasurableSet A) :
    (∑' i, ENNReal.ofReal (sectorProbe (A.indicator (b i)) ψ).re) =
      ENNReal.ofReal (∑ σ, ∫ x, (∑ j, A.indicator (fun _ => (1 : ℝ)) (pos x j)) *
        ‖ψ σ x‖ ^ 2) := by
  cases n with
  | zero => simp [sectorProbe]
  | succ n =>
    have hp (i : ι) (j : Fin (n+1)) (σ : Spins (n+1)) :
        0 ≤ ∫ z, ‖sliceOverlap (A.indicator (b i)) j (ψ σ) z‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    simp_rw [fun i => sectorProbe_eq_sliceOverlap ((Lp.memLp (b i)).indicator hA.nullMeasurableSet) hψ,
      Complex.ofReal_re, fun i => ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (fun j _ => Finset.sum_nonneg (s := Finset.univ) fun σ _ => hp i j σ),
      fun i j => ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun σ _ => hp i j σ)]
    rw [tsum_sum]
    simp_rw [tsum_sum (α := ι), fun σ j => slot_trace_region b (hψ σ) j hA]
    have hi (x : R3) : 0 ≤ A.indicator (fun _ => (1 : ℝ)) x := by
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
    rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg (fun σ _ => integral_nonneg fun x =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => hi _) (sq_nonneg _))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ =>
      mul_nonneg (hi _) (sq_nonneg _))]
    intro j _
    refine (((hψ σ).integrable_norm_pow two_ne_zero).indicator
      ((continuous_pos j).measurable hA)).congr (ae_of_all _ fun x => ?_)
    by_cases hx : pos x j ∈ A <;> simp [Set.indicator, hx]

end ReducedProbe

namespace FockEnsemble

theorem rankOneExpectation_trace_region (Γ : FockEnsemble) (hA : MeasurableSet A) :
    (∑' i, Γ.rankOneExpectation (A.indicator (b i))) = Γ.particlesIn A := by
  unfold rankOneExpectation particlesIn
  rw [tsum_comm]
  refine tsum_congr fun k => ?_
  rw [ENNReal.tsum_mul_left, tsum_comm]
  exact congrArg ((Γ.weight k : ℝ≥0∞) * ·) (tsum_congr fun n =>
    ReducedProbe.sectorProbe_trace_region b ((Γ.vector k).memLp n) hA)

theorem particlesIn_eq_of_rankOneExpectation_eq {Δ : FockEnsemble}
    (h : ∀ u, MemLp u 2 volume → Γ.rankOneExpectation u = Δ.rankOneExpectation u)
    (hA : MeasurableSet A) : Γ.particlesIn A = Δ.particlesIn A := by
  obtain ⟨κ, c, -⟩ := exists_hilbertBasis ℂ SpatialL2
  have : Countable κ := ReducedProbe.basis_countable c
  rw [← Γ.rankOneExpectation_trace_region c hA, ← Δ.rankOneExpectation_trace_region c hA]
  exact tsum_congr fun i => h _ ((Lp.memLp (c i)).indicator hA.nullMeasurableSet)

theorem IsNaturalMatrix.particlesIn (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    (hA : MeasurableSet A) :
    Γ.particlesIn A =
      ∑' i, ENNReal.ofReal (Y.occupation i) * ENNReal.ofReal (∫ y in A, ‖Y.orbital i y‖ ^ 2) := by
  obtain ⟨L⟩ := SlaterLaw.exists_law Y
  rw [← L.particlesIn hA]
  exact particlesIn_eq_of_rankOneExpectation_eq
    (fun _ hu => (h.rankOneExpectation hΓ hu).trans (L.rankOneExpectation hu).symm) hA

theorem IsNaturalMatrix.hasDensity (h : Γ.IsNaturalMatrix Y) (hΓ : Γ.HasMean N)
    {ρ : R3 → ℝ} (hρ : Γ.HasDensity ρ) : Y.HasDensity ρ := by
  let f := fun i x => Y.occupation i * ‖Y.orbital i x‖ ^ 2
  have hf (i : ℕ) : Integrable (f i) := by
    by_cases hi : Y.occupation i = 0
    · simp [f, hi]
    · exact ((Y.memLp i hi).integrable_norm_pow two_ne_zero).const_mul _
  have hfI (i : ℕ) : (∫ x, ‖f i x‖) = Y.occupation i := by
    by_cases hi : Y.occupation i = 0
    · simp [f, hi]
    · simp [f, Real.norm_of_nonneg (mul_nonneg (Y.occupation_nonneg i) (sq_nonneg _)),
        integral_const_mul, Y.integral_norm_sq_orbital hi]
  obtain ⟨σ, hσ, hs, hset⟩ := exists_integrable_hasSum hf
    (by simpa only [hfI] using Y.trace.summable)
  have hn : ∀ᵐ x, 0 ≤ σ x := by
    filter_upwards [hs] with x hx
    exact hx.nonneg fun i => mul_nonneg (Y.occupation_nonneg i) (sq_nonneg _)
  have he : σ =ᵐ[volume] ρ := by
    refine hσ.ae_eq_of_forall_setIntegral_eq _ _ hρ.1 fun A hA _ => ?_
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (ae_restrict_of_ae hn))
      (integral_nonneg_of_ae (ae_restrict_of_ae hρ.2.1))).mp
    rw [← hρ.2.2 A hA, h.particlesIn hΓ hA, ← (hset A).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun x =>
        mul_nonneg (Y.occupation_nonneg i) (sq_nonneg _)) (hset A).summable]
    exact tsum_congr fun i => by rw [integral_const_mul,
      ENNReal.ofReal_mul (Y.occupation_nonneg i)]
  filter_upwards [hs, he] with x hx heq
  rw [← heq]
  exact hx

theorem exists_natural_matrix_with_density (hΓ : Γ.HasMean N)
    {ρ : R3 → ℝ} (hρ : Γ.HasDensity ρ) :
    ∃ Y : DensityMatrix ℂ N, Γ.IsNaturalMatrix Y ∧ Y.HasDensity ρ := by
  obtain ⟨Y, h⟩ := Γ.exists_natural_matrix hΓ
  exact ⟨Y, h, h.hasDensity hΓ hρ⟩

end FockEnsemble
end MolecularGround.Fractional
