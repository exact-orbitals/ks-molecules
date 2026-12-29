module

public import MolecularGround.Fractional.TrimerOneBodyMirror

/-! The even zero-gauge inverse and the odd zero-energy orbital of the
trimer, conditional on the physical odd-occupation and filled-line inputs. -/

open MeasureTheory
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional

/-- The absolute infinitesimal class is unchanged by an almost-everywhere
replacement and a constant change of gauge. -/
theorem inInfinitesimalClass_of_ae_add_const {v w : R3 → ℝ}
    (hw : InInfinitesimalClass w) {c : ℝ} (he : v =ᵐ[volume] fun x => w x + c) :
    InInfinitesimalClass v := by
  have hm : AEStronglyMeasurable v volume := (hw.1.add aestronglyMeasurable_const).congr he.symm
  refine ⟨hm, fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hw.2 ε hε
  refine ⟨C + |c|, fun f df hf => ?_⟩
  obtain ⟨hI, hle⟩ := hC f df hf
  have hnorm : Integrable (fun x => ‖f x‖ ^ 2) := hf.memLp.integrable_norm_pow two_ne_zero
  have hb : ∀ᵐ x, |v x| * ‖f x‖ ^ 2 ≤ |w x| * ‖f x‖ ^ 2 + |c| * ‖f x‖ ^ 2 := by
    filter_upwards [he] with x hx
    rw [hx, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)
  have hp : ∀ᵐ x, 0 ≤ |v x| * ‖f x‖ ^ 2 := ae_of_all _ fun x => by positivity
  have hs := hI.add (hnorm.const_mul |c|)
  have hMabs : AEStronglyMeasurable (fun x => |v x|) volume := by
    simpa only [Real.norm_eq_abs] using hm.norm
  have hM : AEStronglyMeasurable (fun x => |v x| * ‖f x‖ ^ 2) volume :=
    hMabs.mul (hf.memLp.aestronglyMeasurable.norm.pow 2)
  have hI' := hs.mono_nonneg hM hp hb
  refine ⟨hI', ?_⟩
  calc
    _ ≤ ∫ x, |w x| * ‖f x‖ ^ 2 + |c| * ‖f x‖ ^ 2 := integral_mono_ae hI' hs hb
    _ ≤ _ := by
      rw [integral_add hI (hnorm.const_mul |c|), integral_const_mul, add_mul]
      linarith

namespace EquilateralTrimer

variable {D : ℝ} (g : EquilateralTrimer D)

/-- The actual physical inverse at mean (3-t) is mirror-even. If a
closable infinitesimal representative is supplied, its potential gives
membership of the zero-gauge inverse in the same class. -/
theorem exists_even_infinitesimal_stationary_inverse {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {Γ : FockEnsemble} {ρ w : R3 → ℝ}
    (hΓ : Γ.IsGround g.molecule (3 - t)) (hρ : Γ.HasDensity ρ)
    (heven : ρ ∘ g.reflect =ᵐ[volume] ρ)
    (hw : InInfinitesimalClass w) (hwclosable : InClosableClass ℂ w)
    (hrep : Represents (3 - t) w ρ) :
    ∃ (r v : R3 → ℝ) (Y : DensityMatrix ℂ (3 - t)),
      r =ᵐ[volume] ρ ∧ Continuous r ∧ (∀ x, 0 < r x) ∧
      InClosableClass ℂ v ∧ InInfinitesimalClass v ∧ v ∘ g.reflect =ᵐ[volume] v ∧
      Y.IsGround v ∧ Y.HasDensity r ∧ HasStationaryDeterminantMixture Y v ∧
      IsLocallyBounded (fun x => v x + g.molecule.potential x) ∧
      ContDiffOn ℝ ∞ v (Set.range g.molecule.position)ᶜ := by
  have hCharge : totalCharge g.molecule = 3 := by
    change (∑ _i : Fin 3, (1 : ℝ)) = 3
    norm_num
  have hN : 0 < 3 - t := by linarith
  have hZ : 3 - t ≤ totalCharge g.molecule := by rw [hCharge]; linarith
  have hformal := (zeroGivesFormalSolution_iff_actualTwoStay).mpr
    (twoStayGivesFormalSolution_of_singleFromTwo
      (singleFromTwo_of_pairZero (noCompleteEscapeAtPairZero_of_noCompleteEscape noCompleteEscape_verified)))
  obtain ⟨r, v, hae, hc, hp, hv, ⟨Y, hY, hYr, hstat⟩, hb, hs, huniq⟩ :=
    physical_representation_of_providerPositivity hN hZ noZeroInSmallCases_of_variationalEnergy
      (descent_of_noCompleteEscape noCompleteEscape_verified) hformal noFormalSolution_verified hΓ hρ
  have href : r ∘ g.reflect =ᵐ[volume] ρ ∘ g.reflect :=
    g.oneBodyMirror_measurePreserving.quasiMeasurePreserving.ae hae
  have hr : r ∘ g.reflect =ᵐ[volume] r := href.trans (heven.trans hae.symm)
  have hsym := g.inverse_even_of_ae_density hv hY hYr hr
    (fun a ha B hBr hB => (huniq a ha B hBr hB).2)
  obtain ⟨X, hX, hXρ⟩ := hrep
  have hXr : X.HasDensity r := by
    filter_upwards [hXρ, hae] with x hsum hx
    simpa only [hx] using hsum
  obtain ⟨_, c, hc'⟩ := huniq w hwclosable X hXr hX
  have hv' : v =ᵐ[volume] fun x => w x + -c := hc'.mono fun x hx => by
    change w x = v x + c at hx
    change v x = w x + -c
    linarith
  exact ⟨r, v, Y, hae, hc, hp, hv, inInfinitesimalClass_of_ae_add_const hw hv',
    hsym, hY, hYr, hstat, hb, hs⟩

/-- Below trace four there is at most one completely occupied spatial
orbital. -/
theorem filled_index_unique {N : ℝ} (Y : DensityMatrix ℂ N) (hN : N < 4)
    {i j : ℕ} (hi : Y.occupation i = 2) (hj : Y.occupation j = 2) : i = j := by
  by_contra hne
  have hsum := Y.trace.summable.sum_le_tsum {i, j} (fun k _ => Y.occupation_nonneg k)
  rw [Finset.sum_pair hne, hi, hj, Y.trace.tsum_eq] at hsum
  linarith

/-- Under the filled-line parity input, an occupied odd orbital is
necessarily a zero-energy eigenvector for the common representing potential. -/
theorem odd_occupied_zeroGauge {N : ℝ} {v : R3 → ℝ} {Y : DensityMatrix ℂ N}
    (hstat : HasStationaryDeterminantMixture Y v)
    (hfilled : ∀ i, Y.occupation i = 2 → Y.orbital i ∘ g.reflect =ᵐ[volume] Y.orbital i)
    {i : ℕ} (hi : Y.occupation i ≠ 0)
    (hodd : ∀ᵐ x, Y.orbital i (g.reflect x) = -Y.orbital i x) :
    IsFormEigenvector v (Y.orbital i) 0 := by
  obtain ⟨_, _, ε, _, _, _, _, hε⟩ := hstat.witness
  have hlt : Y.occupation i < 2 := by
    refine lt_of_le_of_ne (Y.occupation_le_two i) fun hfull => ?_
    have hz : Y.orbital i =ᵐ[volume] 0 := by
      filter_upwards [hfilled i hfull, hodd] with x he ho
      change Y.orbital i (g.reflect x) = Y.orbital i x at he
      change Y.orbital i x = 0
      have htwo : (2 : ℂ) * Y.orbital i x = 0 := by linear_combination ho - he
      exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
    have hnorm := Y.orthonormal i i hi hi
    simp only [ite_true] at hnorm
    have hI : (∫ x, inner ℂ (Y.orbital i x) (Y.orbital i x)) = 0 := by
      calc
        _ = ∫ _x : R3, (0 : ℂ) :=
          integral_congr_ae (hz.mono fun x hx => by simp [show Y.orbital i x = 0 from hx])
        _ = 0 := by simp
    rw [hI] at hnorm
    exact zero_ne_one hnorm
  have here := hε i hi
  simpa only [here.2.2 hlt] using here.1

/-- It suffices to know one filled even orbital below trace four. -/
theorem odd_occupied_zeroGauge_of_one_filled {N : ℝ} {v : R3 → ℝ} {Y : DensityMatrix ℂ N}
    (hN : N < 4) (hstat : HasStationaryDeterminantMixture Y v)
    {j i : ℕ} (hj : Y.occupation j = 2) (hje : Y.orbital j ∘ g.reflect =ᵐ[volume] Y.orbital j)
    (hi : Y.occupation i ≠ 0) (hodd : ∀ᵐ x, Y.orbital i (g.reflect x) = -Y.orbital i x) :
    IsFormEigenvector v (Y.orbital i) 0 :=
  g.odd_occupied_zeroGauge hstat (fun k hk => by rw [filled_index_unique Y hN hk hj]; exact hje) hi hodd

end EquilateralTrimer

end MolecularGround.Fractional
