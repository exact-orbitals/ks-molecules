module

public import MolecularGround.Fractional.NoninteractingFockForm
public import MolecularGround.Analysis.OneElectronConfig

/-!
# One-coordinate slices of the sector core
-/

open MeasureTheory
open scoped ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional

variable {n : ℕ}

/-- The position of one electron and the remaining configuration, joined in
their original order. -/
def sectorSlotJoin (j : Fin (n + 1)) (p : R3 × Config n) : Config (n + 1) :=
  (oneLeaves j).join (oneConfig p.1) p.2

theorem measurePreserving_sectorSlotJoin (j : Fin (n + 1)) :
    MeasurePreserving (sectorSlotJoin j) :=
  (oneLeaves j).measurePreserving_join.comp
    (oneConfig.measurePreserving.prod (MeasurePreserving.id volume))

@[simp] theorem pos_sectorSlotJoin (j : Fin (n + 1)) (p : R3 × Config n) :
    pos (sectorSlotJoin j p) j = p.1 := by
  simpa only [sectorSlotJoin, oneLeaves_inl, pos_oneConfig] using
    (oneLeaves j).pos_join_inl (oneConfig p.1) p.2 0

theorem contDiff_sectorSlotSlice (j : Fin (n + 1)) (z : Config n) :
    ContDiff ℝ ∞ (fun y : R3 => sectorSlotJoin j (y, z)) := by
  have h (y : R3) : sectorSlotJoin j (y, z) =
      (oneLeaves j).join 0 z + (oneLeaves j).shift (oneConfig y) := by
    rw [← (oneLeaves j).join_eq_add_shift, zero_add]
    rfl
  simp_rw [h]
  exact contDiff_const.add ((oneLeaves j).shift.contDiff.comp oneConfig.contDiff)

/-- Fixing the spectator coordinates of a smooth compact test gives a
smooth compact one-body test in the remaining coordinate. -/
theorem isTest_sectorSlotSlice {ψ : Config (n + 1) → ℂ} (hψ : IsTest ψ)
    (j : Fin (n + 1)) (z : Config n) : IsTest fun y : R3 => ψ (sectorSlotJoin j (y, z)) := by
  refine ⟨hψ.smooth.comp (contDiff_sectorSlotSlice j z), ?_⟩
  refine .intro (hψ.compact.isCompact.image (continuous_pos j)) ?_
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro hsupport
  exact hy ⟨sectorSlotJoin j (y, z), hsupport, pos_sectorSlotJoin j (y, z)⟩

/-- Differentiating a one-coordinate slice picks the sector derivative in
that same coordinate. -/
theorem partialDeriv_sectorSlotSlice {ψ : Config (n + 1) → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (j : Fin (n + 1)) (z : Config n) (a : Fin 3) (y : R3) :
    partialDeriv a (fun t => ψ (sectorSlotJoin j (t, z))) y =
      partialDeriv (j, a) ψ (sectorSlotJoin j (y, z)) := by
  let e := oneLeaves j
  let S : R3 →L[ℝ] Config (n + 1) := e.shift.comp oneConfig.toContinuousLinearMap
  have hslice (t : R3) : sectorSlotJoin j (t, z) = e.join 0 z + S t := by
    change e.join (oneConfig t) z = e.join 0 z + e.shift (oneConfig t)
    rw [← e.join_eq_add_shift, zero_add]
  have hs : S (EuclideanSpace.single a 1) = EuclideanSpace.single (j, a) (1 : ℝ) := by
    let p : Fin 1 × Fin 3 := (0, a)
    let b : Config (n + 1) := EuclideanSpace.single (e (.inl p.1), p.2) 1
    have hb : b = EuclideanSpace.single (j, a) 1 := by
      simp [b, e, p, oneLeaves_inl]
    change e.join (oneConfig (EuclideanSpace.single a 1)) 0 = _
    rw [← hb, ← e.join_leaving_staying b]
    change e.join (oneConfig (EuclideanSpace.single a 1)) 0 =
      e.join (e.leaving (EuclideanSpace.single (e (.inl p.1), p.2) 1))
        (e.staying (EuclideanSpace.single (e (.inl p.1), p.2) 1))
    rw [e.leaving_single_inl, e.staying_single_inl, EuclideanSpace.piLpCongrLeft_single]
    rfl
  have hgrad := ((hψ.differentiable (by simp) (e.join 0 z + S y)).hasFDerivAt.comp y
    (S.hasFDerivAt.const_add (e.join 0 z)))
  simp only [Function.comp_def, ← hslice] at hgrad
  rw [partialDeriv, hgrad.fderiv, partialDeriv]
  exact congrArg _ hs

end MolecularGround.Fractional
