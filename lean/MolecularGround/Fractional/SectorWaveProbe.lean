module

public import MolecularGround.Fractional.SectorProbeClosure
public import MolecularGround.Fractional.SectorReducedProbe

/-!
# A fixed one-body probe as a bounded map of the sector wave
-/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ}

def waveSliceVector (u : R3 → ℂ) (hu : MemLp u 2 volume) (j : Fin (n + 1))
    (f : Lp ℂ 2 (volume : Measure (Config (n + 1)))) :
    Lp ℂ 2 (volume : Measure (Config n)) :=
  (memLp_sliceOverlap hu (Lp.memLp f) j).toLp _

theorem waveSliceVector_ae (u : R3 → ℂ) (hu : MemLp u 2 volume) (j : Fin (n + 1))
    (f : Lp ℂ 2 (volume : Measure (Config (n + 1)))) :
    (waveSliceVector u hu j f : Config n → ℂ) =ᵐ[volume] sliceOverlap u j f :=
  (memLp_sliceOverlap hu (Lp.memLp f) j).coeFn_toLp

theorem sliceOverlap_eq_of_wave_ae (u : R3 → ℂ) (j : Fin (n + 1))
    {f g : Config (n + 1) → ℂ} (h : f =ᵐ[volume] g) :
    sliceOverlap u j f =ᵐ[volume] sliceOverlap u j g := by
  have hp := (measurePreserving_sectorSlotJoin j).quasiMeasurePreserving.ae h
  have hp' := (Measure.measurePreserving_swap (μ := (volume : Measure (Config n)))
    (ν := (volume : Measure R3))).quasiMeasurePreserving.ae hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp'] with z hz
  exact integral_congr_ae (hz.mono fun y hy => by
    change f (sectorSlotJoin j (y, z)) = g (sectorSlotJoin j (y, z)) at hy
    exact congrArg (inner ℂ (u y)) hy)

def waveSliceLinear (u : R3 → ℂ) (hu : MemLp u 2 volume) (j : Fin (n + 1)) :
    Lp ℂ 2 (volume : Measure (Config (n + 1))) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (Config n)) where
  toFun := waveSliceVector u hu j
  map_add' f g := by
    apply Lp.ext
    filter_upwards [waveSliceVector_ae u hu j (f + g), waveSliceVector_ae u hu j f,
      waveSliceVector_ae u hu j g,
      Lp.coeFn_add (waveSliceVector u hu j f) (waveSliceVector u hu j g),
      sliceOverlap_eq_of_wave_ae u j (Lp.coeFn_add f g),
      ae_memLp_slice (Lp.memLp f) j, ae_memLp_slice (Lp.memLp g) j]
      with z hz hf hg hadd hs hm hn
    rw [hz, hadd, Pi.add_apply, hf, hg, hs]
    unfold sliceOverlap
    simp only [Pi.add_apply, inner_add_right]
    have hi {a : R3 → ℂ} (ha : MemLp a 2 volume) :
        Integrable (fun y => inner ℂ (u y) (a y)) := by
      refine (L2.integrable_inner (𝕜 := ℂ) (hu.toLp _) (ha.toLp _)).congr ?_
      filter_upwards [hu.coeFn_toLp, ha.coeFn_toLp] with y hy1 hy2
      rw [hy1, hy2]
    exact integral_add (hi hm) (hi hn)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [waveSliceVector_ae u hu j (c • f), waveSliceVector_ae u hu j f,
      Lp.coeFn_smul c (waveSliceVector u hu j f),
      sliceOverlap_eq_of_wave_ae u j (Lp.coeFn_smul c f)] with z h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4]
    unfold sliceOverlap
    change (∫ y, inner ℂ (u y) (c • f (sectorSlotJoin j (y, z)))) =
      c • ∫ y, inner ℂ (u y) (f (sectorSlotJoin j (y, z)))
    calc
      _ = ∫ y, c * inner ℂ (u y) (f (sectorSlotJoin j (y, z))) := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => inner_smul_right (u y) (f (sectorSlotJoin j (y, z))) c
      _ = _ := integral_const_mul _ _

theorem norm_sq_waveSliceVector (u : R3 → ℂ) (hu : MemLp u 2 volume) (j : Fin (n + 1))
    (f : Lp ℂ 2 (volume : Measure (Config (n + 1)))) :
    ‖waveSliceVector u hu j f‖ ^ 2 = ∫ z, ‖sliceOverlap u j f z‖ ^ 2 :=
  by
    let h := memLp_sliceOverlap hu (Lp.memLp f) j
    change ‖h.toLp _‖ ^ 2 = _
    rw [Lp.norm_toLp, toReal_eLpNorm_sq h]

/-- Contraction with a fixed spatial bra is continuous and complex-linear
in the full sector wave. -/
def waveSliceMap (u : R3 → ℂ) (hu : MemLp u 2 volume) (j : Fin (n + 1)) :
    Lp ℂ 2 (volume : Measure (Config (n + 1))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Config n)) :=
  (waveSliceLinear u hu j).mkContinuous ‖hu.toLp u‖ fun f => by
    apply le_of_sq_le_sq _ (by positivity)
    change ‖waveSliceVector u hu j f‖ ^ 2 ≤ (‖hu.toLp u‖ * ‖f‖) ^ 2
    rw [norm_sq_waveSliceVector, mul_pow, ← integral_norm_sq_eq_norm_toLp (f := u) hu]
    have h := integral_sliceOverlap_sq_le hu (Lp.memLp f) j
    have hn : (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
      calc
        _ = (eLpNorm (f : Config (n + 1) → ℂ) 2 volume).toReal ^ 2 :=
          (toReal_eLpNorm_sq (Lp.memLp f)).symm
        _ = ‖(Lp.memLp f).toLp (f : Config (n + 1) → ℂ)‖ ^ 2 := by rw [Lp.norm_toLp]
        _ = ‖f‖ ^ 2 := by rw [Lp.toLp_coeFn]
    rwa [hn] at h

end MolecularGround.Fractional
