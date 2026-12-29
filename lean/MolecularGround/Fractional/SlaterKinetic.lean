module

public import MolecularGround.Fractional.SlaterProbeExpectations
public import MolecularGround.Analysis.Factors

/-!
# Weak derivatives and kinetic energy of Slater determinants

In a tensor product a spatial derivative acts only on its own coordinate.
The spin-summed energy then follows from the spectator pairing formula.
-/

open MeasureTheory Equiv
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.SlaterFamily

variable {n : ℕ}

private def insertPos (j : Fin (n+1)) (z : Config n) (y : R3) :=
  (oneLeaves j).join (oneConfig y) z

private lemma test_insertPos {η : Config (n+1) → ℝ} (hη : IsTest η)
    (j : Fin (n+1)) (z : Config n) :
    IsTest (η ∘ insertPos j z) ∧ ∀ a y, partialDeriv a (η ∘ insertPos j z) y =
      partialDeriv (j, a) η (insertPos j z y) := by
  let e := oneLeaves j
  let T := e.shift.comp oneConfig.toContinuousLinearEquiv.toContinuousLinearMap
  have he : insertPos j z = fun y => e.join 0 z + T y := by
    funext y
    have h := e.join_eq_add_shift 0 (oneConfig y) z
    rw [zero_add] at h
    exact h
  have hT (a : Fin 3) : T (EuclideanSpace.single a 1) =
      EuclideanSpace.single (j,a) 1 := by
    change e.join (oneConfig (EuclideanSpace.single a 1)) 0 = _
    unfold oneConfig
    rw [EuclideanSpace.piLpCongrLeft_single]
    change e.join (EuclideanSpace.single (0,a) 1) 0 = _
    have h := e.join_leaving_staying (EuclideanSpace.single (e (.inl 0), a) 1)
    rw [e.leaving_single_inl (0,a), e.staying_single_inl (0,a)] at h
    simpa [e, oneLeaves_inl] using h
  refine ⟨⟨hη.smooth.comp ?_, ?_⟩, fun a y => ?_⟩
  · rw [he]
    exact contDiff_const.add T.contDiff
  · refine HasCompactSupport.of_support_subset_isCompact
      (hη.compact.image (continuous_pos j)) fun y hy => ?_
    refine ⟨insertPos j z y, subset_tsupport η hy, ?_⟩
    have h := (oneLeaves j).pos_join_inl (oneConfig y) z 0
    rwa [oneLeaves_inl, pos_oneConfig] at h
  · have h : HasFDerivAt (insertPos j z) T y := by
      rw [he]
      exact T.hasFDerivAt.const_add _
    have hh := ((hη.smooth.differentiable (by simp)) (insertPos j z y)).hasFDerivAt.comp y h
    rw [partialDeriv, hh.fderiv, partialDeriv, ← hT]
    rfl

private lemma integral_insertPos {f : Config (n+1) → ℂ} (hf : Integrable f) (j : Fin (n+1)) :
    (∫ x, f x) = ∫ z, ∫ y, f (insertPos j z y) := by
  rw [← ((oneLeaves j).integrable_join hf).2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact (oneConfig.measurePreserving.integral_comp oneConfig.toHomeomorph.measurableEmbedding
    (fun X => f ((oneLeaves j).join X z))).symm

variable (F : SlaterFamily n)

def gradient (D : Fin 3 → Fin n → Fin 2 → R3 → ℂ) (σ : Spins n) (p : Fin n × Fin 3) :=
  F.slotWave (D p.2) p.1 σ

variable {D : Fin 3 → Fin n → Fin 2 → R3 → ℂ}

private lemma h1_term
    (hD : ∀ i s, HasH1Gradient (F.orbital i s) (fun a => D a i s))
    (π : Perm (Fin n)) (σ : Spins n) :
    HasH1Gradient (F.term π σ) (fun p => F.slotTerm (D p.2) p.1 π σ) := by
  have hm (p : Fin n × Fin 3) := F.memLp_slotTerm (D p.2)
    (fun i s => (hD i s).memLp_gradient p.2) p.1 π σ
  refine ⟨F.memLp_term π σ, hm, ?_⟩
  intro η hη p
  obtain ⟨j,a⟩ := p
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [integral_insertPos ((hη.partialDeriv (j,a)).integrable_smul (F.memLp_term π σ)) j,
      integral_insertPos (hη.integrable_smul (hm (j,a))) j, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    let e := oneLeaves j
    let c := ∏ i : Fin n, F.orbital (π (e (.inr i))) (σ (e (.inr i))) (pos z i)
    have ht (G : Fin (n+1) → Fin 2 → R3 → ℂ) (y : R3) :
        F.slotTerm G j π σ (insertPos j z y) = G (π j) (σ j) y * c := by
      unfold slotTerm insertPos
      rw [← e.prod_comp, Fintype.prod_sum_type]
      have hh (i : Fin n) : e (.inr i) ≠ j := by
        intro hi
        exact Sum.inr_ne_inl (e.injective (hi.trans (oneLeaves_inl j 0).symm))
      change (∏ i : Fin 1, _) * (∏ i : Fin n, _) = _
      simp only [show oneLeaves j = e from rfl, e.pos_join_inl, e.pos_join_inr, pos_oneConfig]
      simp only [
        show ∀ i, e (.inl i) = j from oneLeaves_inl j, hh, ↓reduceIte, Fintype.prod_unique, c]
    have hf (y : R3) : F.term π σ (insertPos j z y) = F.orbital (π j) (σ j) y * c := by
      simpa only [slotTerm, ite_self, term] using ht F.orbital y
    obtain ⟨hφ, hφ'⟩ := test_insertPos hη j z
    have hv := (hD (π j) (σ j)).weak _ hφ a
    simp_rw [hφ', Function.comp_apply] at hv
    simp_rw [hf, ht, ← smul_mul_assoc, integral_mul_const, hv, neg_mul]

lemma h1_wave (hD : ∀ i s, HasH1Gradient (F.orbital i s) (fun a => D a i s))
    (σ : Spins n) : HasH1Gradient (F.wave σ) (F.gradient D σ) := by
  rw [show F.wave σ = _ from funext (F.wave_eq_sum σ)]
  exact HasH1Gradient.sum Finset.univ fun π _ =>
    (F.h1_term hD π σ).clm (ContinuousLinearMap.mul ℝ ℂ (coeff π))

private lemma norm_pair {α : Type} [MeasureSpace α] (f : α → ℂ) :
    Complex.ofReal (∫ x, ‖f x‖ ^ 2) = ∫ x, inner ℂ (f x) (f x) := by
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun x => by simp)

lemma sum_slotWave_norm (G : Fin n → Fin 2 → R3 → ℂ) (hG : ∀ i s, MemLp (G i s) 2 volume) :
    (∑ j, ∑ σ, ∫ x, ‖F.slotWave G j σ x‖ ^ 2) = ∑ i, ∑ s, ∫ y, ‖G i s y‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum, norm_pair]
  exact F.sum_slotWave_pair G G hG hG

/-- The kinetic part of the sector energy is the sum of the occupied spin-orbital
kinetic energies, with no interaction or potential term. -/
lemma kinetic (hD : ∀ i s, HasH1Gradient (F.orbital i s) (fun a => D a i s)) :
    (∑ σ, ∫ x, (1 / 2 : ℝ) * ∑ p, ‖F.gradient D σ p x‖ ^ 2) =
      ∑ i, ∑ s, (1 / 2 : ℝ) * ∫ y, ∑ a, ‖D a i s y‖ ^ 2 := by
  have hl (σ : Spins n) :
      (∫ x, ∑ p, ‖F.gradient D σ p x‖ ^ 2) = ∑ p, ∫ x, ‖F.gradient D σ p x‖ ^ 2 :=
    integral_finsetSum _ fun p _ =>
      ((F.h1_wave hD σ).memLp_gradient p).integrable_norm_pow two_ne_zero
  have hr (i : Fin n) (s : Fin 2) :
      (∫ y, ∑ a, ‖D a i s y‖ ^ 2) = ∑ a, ∫ y, ‖D a i s y‖ ^ 2 :=
    integral_finsetSum _ fun a _ => ((hD i s).memLp_gradient a).integrable_norm_pow two_ne_zero
  simp_rw [integral_const_mul, hl, hr, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [show ∀ a, (∑ j, ∑ σ, ∫ x, ‖F.gradient D σ (j,a) x‖ ^ 2) =
    ∑ i, ∑ s, ∫ y, ‖D a i s y‖ ^ 2 from fun a =>
      F.sum_slotWave_norm (D a) (fun i s => (hD i s).memLp_gradient a)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable {N : ℝ} {Y : DensityMatrix ℂ N}
    {g : ℕ → Fin 3 → R3 → ℂ}

def spinGradient (l : Fin n ↪ ℕ × Fin 2) (g : ℕ → Fin 3 → R3 → ℂ)
    (a : Fin 3) (i : Fin n) (s : Fin 2) (x : R3) : ℂ :=
  if s = (l i).2 then g (l i).1 a x else 0

lemma h1_spin (l : Fin n ↪ ℕ × Fin 2) (h : ∀ i, Y.occupation (l i).1 ≠ 0)
    (hg : ∀ i, Y.occupation i ≠ 0 → HasH1Gradient (Y.orbital i) (g i))
    (i : Fin n) (s : Fin 2) :
    HasH1Gradient ((ofOccupied Y l h).orbital i s) (fun a => spinGradient l g a i s) := by
  by_cases hs : s = (l i).2
  · unfold spinGradient
    simpa [ofOccupied, hs] using hg _ (h i)
  · refine ⟨(ofOccupied Y l h).memLp i s, fun a => ?_, fun η _ a => ?_⟩
    · unfold spinGradient
      simp [hs]
    · simp [spinGradient, ofOccupied, hs]

theorem kinetic_ofOccupied (l : Fin n ↪ ℕ × Fin 2) (h : ∀ i, Y.occupation (l i).1 ≠ 0)
    (hg : ∀ i, Y.occupation i ≠ 0 → HasH1Gradient (Y.orbital i) (g i)) :
    (∑ σ, ∫ x, (1 / 2 : ℝ) * ∑ p,
      ‖(ofOccupied Y l h).gradient (spinGradient l g) σ p x‖ ^ 2) =
      ∑ i, (1 / 2 : ℝ) * ∫ y, ∑ a, ‖g (l i).1 a y‖ ^ 2 := by
  rw [kinetic _ (h1_spin l h hg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (l i).2]
  · simp [spinGradient]
  · intro s hs
    simp [spinGradient, hs]

end MolecularGround.Fractional.SlaterFamily
