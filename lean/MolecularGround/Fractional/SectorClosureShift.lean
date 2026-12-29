module

public import MolecularGround.Fractional.NoninteractingSectorLower
public import MolecularGround.Fractional.SectorSliceClosedRecovery

/-!
# Changing the shift in sector recovery

The graph domains are independent of an additive shift. On physical
waves the energy correction is the number of particles times the
change in shift times the spin-summed squared norm.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround.Fractional.SectorRecovery

variable {n : ℕ} {r t : ℝ} {v : R3 → ℝ} {ψ : Spins n → Config n → ℂ}

lemma core_shift (hv : LocallyIntegrable v volume) (hψ : IsSectorTest ψ) (r t : ℝ) :
    noninteractingSectorCore v t ψ = noninteractingSectorCore v r ψ +
      (n : ℝ) * (t-r) * sectorNormSq ψ := by
  cases n with
  | zero => simp
  | succ n =>
    rw [noninteractingSectorCore, noninteractingSectorCore, sectorNormSq, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hp : Integrable (fun x => (∑ j, (v (pos x j) + r)) * ‖ψ σ x‖ ^ 2) := by
      simp_rw [Finset.sum_mul]
      exact integrable_finsetSum _ fun j _ =>
        integrable_sectorSlotPotential (hv.add (locallyIntegrable_const r)) (hψ.1 σ) j
    have hn := ((hψ.1 σ).memLp.integrable_norm_pow two_ne_zero).const_mul
      (((n+1 : ℕ) : ℝ) * (t-r))
    rw [add_assoc, ← integral_const_mul (((n+1 : ℕ) : ℝ) * (t-r)), ← integral_add hp hn]
    apply congrArg (fun z : ℝ => (1/2 : ℝ) * (∫ x, ∑ a, ‖partialDeriv a (ψ σ) x‖ ^ 2) + z)
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

lemma norm_eq {f : Config n → ℂ} (hf : MemLp f 2 volume) : (∫ x, ‖f x‖ ^ 2) = ‖hf.toLp f‖ ^ 2 := by
  rw [Lp.norm_toLp, toReal_eLpNorm_sq hf]

lemma norm_tendsto {α : Type*} {l : Filter α} {u : α → Spins n → Config n → ℂ}
    (hu : ∀ k σ, MemLp (u k σ) 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume)
    (ht : ∀ σ, Tendsto (fun k => eLpNorm (u k σ - ψ σ) 2 volume) l (𝓝 0)) :
    Tendsto (fun k => sectorNormSq (u k)) l (𝓝 (sectorNormSq ψ)) := by
  unfold sectorNormSq
  refine tendsto_finsetSum _ fun σ _ => ?_
  simp_rw [fun k => norm_eq (hu k σ),
    norm_eq (hψ σ)]
  exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => hu k σ) _ (hψ σ)).mpr
    (ht σ)).norm.pow 2


lemma norm_diff_tendsto {u : ℕ → Spins n → Config n → ℂ}
    (hu : ∀ k σ, MemLp (u k σ) 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume)
    (ht : ∀ σ, Tendsto (fun k => eLpNorm (u k σ - ψ σ) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => sectorNormSq (u p.1 - u p.2)) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ _σ : Spins n, (0 : ℝ) by simp]
  unfold sectorNormSq
  refine tendsto_finsetSum _ fun σ _ => ?_
  have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => hu k σ) _ (hψ σ)).mpr (ht σ)
  have h := ((hh.comp (tendsto_fst (g := (atTop : Filter ℕ)))).sub
    (hh.comp tendsto_snd)).norm.pow 2
  rw [← prod_atTop_atTop_eq]
  simp only [sub_self, norm_zero, zero_pow two_ne_zero] at h
  refine h.congr fun p => ?_
  exact ((norm_eq ((hu p.1 σ).sub (hu p.2 σ))).trans (by rw [MemLp.toLp_sub (hu p.1 σ) (hu p.2 σ)]; rfl)).symm

lemma isTest_sub {f g : Spins n → Config n → ℂ}
    (hf : IsSectorTest f) (hg : IsSectorTest g) : IsSectorTest (f-g) := by
  refine ⟨fun σ => ⟨(hf.1 σ).smooth.sub (hg.1 σ).smooth,
    (hf.1 σ).compact.sub (hg.1 σ).compact⟩, fun π σ => ?_⟩
  filter_upwards [hf.2 π σ, hg.2 π σ] with x hx hy
  simp only [Pi.sub_apply, hx, hy, mul_sub]

lemma closed_shift (hv : LocallyIntegrable v volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume)
    {E : ℝ} (h : HasClosedNoninteractingSectorValue v r ψ E) (t : ℝ) :
    HasClosedNoninteractingSectorValue v t ψ (E + n * (t-r) * sectorNormSq ψ) := by
  obtain ⟨u,hu,hc,ht,hE⟩ := h
  have hm := fun k σ => ((hu k).1 σ).memLp
  refine ⟨u,hu,?_,ht,?_⟩
  · have hz := hc.add ((norm_diff_tendsto hm hψ ht).const_mul (n * (t-r)))
    rw [mul_zero, add_zero] at hz
    exact hz.congr fun p => (core_shift hv (isTest_sub (hu p.1) (hu p.2)) r t).symm
  · exact (hE.add ((norm_tendsto hm hψ ht).const_mul (n * (t-r)))).congr fun k =>
      (core_shift hv (hu k) r t).symm

lemma norm_nonneg (ψ : Spins n → Config n → ℂ) : 0 ≤ sectorNormSq ψ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem ClosureLaws.of_add_one (laws : ClosureLaws v (r+1))
    (hv : InClosableClass ℂ v) (hs : ValidFormShift ℂ v r) : ClosureLaws v r := by
  constructor
  · intro n ψ hψ hm
    have hsub : {f : Spins (n+1) → Config (n+1) → ℂ |
        (∀ σ, MemLp (f σ) 2 volume) ∧ ∃ E, HasClosedNoninteractingSectorValue v r f E} ⊆
        {f | (∀ σ, MemLp (f σ) 2 volume) ∧ ∃ E, HasClosedNoninteractingSectorValue v (r+1) f E} := by
      rintro f ⟨hf,E,hE⟩
      exact ⟨hf,_,closed_shift hv.locallyIntegrable hf hE _⟩
    obtain ⟨E,hE⟩ := laws.span hψ (Submodule.span_mono hsub hm)
    exact ⟨_, closed_shift hv.locallyIntegrable hψ hE _⟩
  · rintro n ψ hψ u hu ht ⟨C,hC⟩
    obtain ⟨D,hD⟩ := (norm_tendsto hu hψ ht).bddAbove_range
    suffices ∃ E, HasClosedNoninteractingSectorValue v (r+1) ψ E by
      obtain ⟨E,hE⟩ := this
      exact ⟨_, closed_shift hv.locallyIntegrable hψ hE _⟩
    refine laws.bounded hψ u hu ht ⟨C + ((n+1 : ℕ) : ℝ) * D, fun l => ?_⟩
    obtain ⟨E,he,hE⟩ := hC l
    refine ⟨_, ?_, closed_shift hv.locallyIntegrable (hu l) hE _⟩
    rw [add_sub_cancel_left, mul_one]
    exact add_le_add he (mul_le_mul_of_nonneg_left (hD ⟨l,rfl⟩) (Nat.cast_nonneg _))
  · intro n ψ E hψ hE
    have h := laws.trace hψ (closed_shift hv.locallyIntegrable hψ hE (r+1))
    rw [sectorSliceTrace_add_one hv hs hψ, add_sub_cancel_left, mul_one,
      ENNReal.ofReal_add (hE.nonneg_of_validShift hv.locallyIntegrable hs)
        (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg ψ)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at h
    exact (ENNReal.add_left_inj (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top)).mp h

end MolecularGround.Fractional.SectorRecovery
