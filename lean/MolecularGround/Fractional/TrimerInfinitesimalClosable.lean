module

public import MolecularGround.Fractional.TrimerOddOrbitals

/-! The infinitesimal form bound supplies the closed-form domain used by
mirror-invariant real-mean representations. -/

open Filter MeasureTheory Topology
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional

private lemma abs_potential_integral_le (v : R3 → ℝ) (f : R3 → ℂ) :
    |∫ x, v x * ‖f x‖ ^ 2| ≤ ∫ x, |v x| * ‖f x‖ ^ 2 := by
  have h (x : R3) : ‖v x * ‖f x‖ ^ 2‖ = |v x| * ‖f x‖ ^ 2 := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ∫ x, ‖v x * ‖f x‖ ^ 2‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ = _ := integral_congr_ae (ae_of_all _ h)

/-- The absolute infinitesimal form bound implies local integrability,
semiboundedness and closability on the actual test core. -/
theorem InInfinitesimalClass.inClosableClass_complex {v : R3 → ℝ}
    (hv : InInfinitesimalClass v) : InClosableClass ℂ v := by
  obtain ⟨C, hC⟩ := hv.2 (1 / 4) (by norm_num)
  have hbound {f : R3 → ℂ} (hf : IsTest f) :
      |∫ x, v x * ‖f x‖ ^ 2| ≤
        (1 / 4) * (∫ x, ∑ a, ‖partialDeriv a f x‖ ^ 2) + C * (∫ x, ‖f x‖ ^ 2) :=
    (abs_potential_integral_le v f).trans (hC _ _ hf.hasH1Gradient).2
  have hlower {f : R3 → ℂ} (hf : IsTest f) :
      (1 / 4) * (∫ x, ∑ a, ‖partialDeriv a f x‖ ^ 2) ≤
        potentialForm v f + C * (∫ x, ‖f x‖ ^ 2) := by
    unfold potentialForm
    linarith [neg_abs_le (∫ x, v x * ‖f x‖ ^ 2), hbound hf]
  refine ⟨?_, ⟨C, fun f hf => ?_⟩, ?_⟩
  · rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨ζ, hζ, _, _, V, _, hKV, hζone⟩ := exists_cutoff_eq_one isOpen_univ hK (Set.subset_univ _)
    let f : R3 → ℂ := fun x => Complex.ofReal (ζ x)
    have hf : IsTest f := ⟨Complex.ofRealCLM.contDiff.comp hζ.smooth,
      hζ.compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩
    have hi := (hC _ _ hf.hasH1Gradient).1.integrableOn (s := K)
    have hvK : IntegrableOn (fun x => |v x|) K := hi.congr_fun
      (fun x hx => by simp [f, hζone x (hKV hx)]) hK.measurableSet
    change Integrable v (volume.restrict K)
    change Integrable (fun x => |v x|) (volume.restrict K) at hvK
    exact (integrable_norm_iff (hv.1.mono_measure Measure.restrict_le_self)).mp
      (by simpa only [Real.norm_eq_abs] using hvK)
  · have hn : 0 ≤ ∫ x, ∑ a, ‖partialDeriv a f x‖ ^ 2 := by positivity
    linarith [hlower hf]
  · intro f hf hz
    have hfL : L2Limit Set.univ f (fun _ => 0) :=
      ⟨fun k => (hf.1 k).memLp, MemLp.zero', hz, by simp, by simp⟩
    have hmass := hz.tendsto_integral_sub_sq fun k => (hf.1 k).memLp
    have hGdiff : Tendsto (fun p : ℕ × ℕ => ∫ x, ∑ a,
        ‖partialDeriv a (f p.1 - f p.2) x‖ ^ 2) atTop (𝓝 0) := by
      have hhi := ((hf.2.add (hmass.const_mul C)).const_mul 4)
      simp only [mul_zero, add_zero] at hhi
      refine squeeze_zero (fun _ => by positivity) (fun p => ?_) hhi
      have he := hlower (isTest_sub (hf.1 p.1) (hf.1 p.2))
      change (1 / 4) * (∫ x, ∑ a, ‖partialDeriv a (f p.1 - f p.2) x‖ ^ 2) ≤
        potentialForm v (f p.1 - f p.2) + C * (∫ x, ‖f p.1 x - f p.2 x‖ ^ 2) at he
      linarith
    have hm (k : ℕ) (a : Fin 3) : MemLp (partialDeriv a (f k)) 2 volume :=
      ((hf.1 k).partialDeriv a).memLp
    have hlim (a : Fin 3) : ∃ Z, L2Limit Set.univ (fun k => partialDeriv a (f k)) Z := by
      let B (k : ℕ) := (hm k a).toLp (partialDeriv a (f k))
      have hCauchy : CauchySeq B := cauchySeq_iff_norm_sq.2
        (squeeze_zero (fun _ => sq_nonneg _) (fun p => ?_) hGdiff)
      · obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hCauchy
        have hZm : MemLp Z 2 volume := Lp.memLp Z
        refine ⟨Z, fun k => hm k a, hZm, ?_, by simp, by simp⟩
        rw [← Lp.toLp_coeFn Z hZm] at hZ
        exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ Z hZm).1 hZ
      · dsimp only [B]
        rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm_sq ((hm p.1 a).sub (hm p.2 a))]
        have hdiff_eq : partialDeriv a (f p.1) - partialDeriv a (f p.2) =
            partialDeriv a (f p.1 - f p.2) :=
          funext fun x => (partialDeriv_sub (hf.1 p.1) (hf.1 p.2) a x).symm
        rw [hdiff_eq]
        have hdiff := (isTest_sub (hf.1 p.1) (hf.1 p.2)).hasH1Gradient
        exact integral_mono ((hdiff.memLp_gradient a).integrable_norm_pow two_ne_zero)
          (integrable_finsetSum _ fun i _ => (hdiff.memLp_gradient i).integrable_norm_pow two_ne_zero)
          (fun x => Finset.single_le_sum
            (f := fun i : Fin 3 => ‖partialDeriv i (f p.1 - f p.2) x‖ ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ a))
    choose Z hZ using hlim
    have hgrad := HasH1Gradient.of_limit (fun k => (hf.1 k).hasH1Gradient) hfL hZ
    have hzero : HasH1Gradient (fun _ : R3 => (0 : ℂ)) (fun _ _ => 0) :=
      ⟨MemLp.zero', fun _ => MemLp.zero', fun η _ i => by simp⟩
    have hG : Tendsto (fun k => ∫ x, ∑ a, ‖partialDeriv a (f k) x‖ ^ 2) atTop (𝓝 0) := by
      have hcomp (a : Fin 3) : Tendsto (fun k => ∫ x, ‖partialDeriv a (f k) x‖ ^ 2) atTop (𝓝 0) := by
        have heq := hgrad.gradient_ae_eq hzero (Filter.EventuallyEq.rfl) a
        have ht := (hZ a).tendsto_integral_sq
        rw [integral_congr_ae (heq.mono fun x hx => by simp [hx] :
          (fun x => ‖Z a x‖ ^ 2) =ᵐ[volume] fun _ => 0), integral_zero] at ht
        exact ht
      have hsum := tendsto_finsetSum Finset.univ fun a _ => hcomp a
      simp only [Finset.sum_const_zero] at hsum
      exact hsum.congr fun k => (integral_finsetSum _
        fun a _ => (hm k a).integrable_norm_pow two_ne_zero).symm
    have hmass' := hfL.tendsto_integral_sq
    simp only [norm_zero, zero_pow two_ne_zero, integral_zero] at hmass'
    have hVabs : Tendsto (fun k => |∫ x, v x * ‖f k x‖ ^ 2|) atTop (𝓝 0) := by
      have hh := (hG.const_mul (1 / 4)).add (hmass'.const_mul C)
      simp only [mul_zero, add_zero] at hh
      exact squeeze_zero (fun _ => abs_nonneg _) (fun k => hbound (hf.1 k)) hh
    have hV := (tendsto_zero_iff_abs_tendsto_zero (fun k => ∫ x, v x * ‖f k x‖ ^ 2)).2 hVabs
    simpa only [potentialForm, mul_zero, add_zero] using ((hG.const_mul (1 / 2)).add hV)

namespace EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- The common even zero-gauge inverse inherits the infinitesimal form class
from any representative in that class. -/
theorem exists_even_infinitesimal_stationary_inverse_of_C1 {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {Γ : FockEnsemble} {ρ w : R3 → ℝ}
    (hΓ : Γ.IsGround g.molecule (3 - t)) (hρ : Γ.HasDensity ρ)
    (heven : ρ ∘ g.reflect =ᵐ[volume] ρ) (hw : InInfinitesimalClass w)
    (hrep : Represents (3 - t) w ρ) :
    ∃ (r v : R3 → ℝ) (Y : DensityMatrix ℂ (3 - t)),
      r =ᵐ[volume] ρ ∧ Continuous r ∧ (∀ x, 0 < r x) ∧
      InClosableClass ℂ v ∧ InInfinitesimalClass v ∧ v ∘ g.reflect =ᵐ[volume] v ∧
      Y.IsGround v ∧ Y.HasDensity r ∧ HasStationaryDeterminantMixture Y v ∧
      IsLocallyBounded (fun x => v x + g.molecule.potential x) ∧
      ContDiffOn ℝ ∞ v (Set.range g.molecule.position)ᶜ :=
  g.exists_even_infinitesimal_stationary_inverse ht ht' hΓ hρ heven hw hw.inClosableClass_complex hrep

end EquilateralTrimer

end MolecularGround.Fractional
