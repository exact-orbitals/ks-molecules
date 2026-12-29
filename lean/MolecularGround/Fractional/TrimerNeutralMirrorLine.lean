module

public import MolecularGround.Fractional.TrimerLabeledModes

/-! A scalar component with one fixed down-spin index has a unique
mirror-even line inside the exact six-dimensional spatial cluster. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.LocalizedGap

private theorem mirror_exchange_double_orbit (i : Labels) :
    i = 1 ∨ i = Motion.s ∨ i = Central.swap ∨ i = Motion.s * Central.swap ∨
      Motion.s * i = i * Central.swap := by
  revert i
  decide +kernel

/-- The low scalar line fixed by the spatial mirror and odd under the swap of
the two up-spin indices. In the chosen spin coordinates the down spin is last. -/
def MirrorEvenOdd {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap)
    (H : HeatResolvent g.molecule) (x : G.block g H) : Prop :=
  (Motion.mirror g).pull x = (x : HeatSpace) ∧
  (Motion.electrons g.molecule Central.swap).pull x = -(x : HeatSpace)

variable {D : ℝ} (g : EquilateralTrimer D) (G : LocalizedGap) (H : HeatResolvent g.molecule)
    (hD : 384 * G.R ≤ D) (hRadial : G.Radial)
include hD hRadial

private theorem mirrorEvenOdd_coefficients {x : G.block g H} (hx : MirrorEvenOdd g G H x) :
    (∀ i, G.overlapEquiv g H hD x (Motion.s * i) = G.overlapEquiv g H hD x i) ∧
    (∀ i, G.overlapEquiv g H hD x (i * Central.swap) = -G.overlapEquiv g H hD x i) := by
  have hm : G.action g H (Motion.mirror g) x = x := Subtype.ext hx.1
  have hp : G.action g H (Motion.electrons g.molecule Central.swap) x = -x := Subtype.ext hx.2
  constructor
  · intro i
    rw [← G.overlap_action g H hD (Motion.mirror g) i (Motion.s * i)
      (Motion.mirror_product g G hRadial i) x, hm]
  · intro i
    rw [← G.overlap_action g H hD (Motion.electrons g.molecule Central.swap) i
      (i * Central.swap) (product_permute g G Central.swap i) x, hp, map_neg]
    rfl

/-- In the exact low cluster the neutral mirror-even fixed-spin component is
determined by a single ordered-site overlap. -/
theorem mirrorEvenOdd_coordinate_injective {x y : G.block g H}
    (hx : MirrorEvenOdd g G H x) (hy : MirrorEvenOdd g G H y)
    (hxy : G.overlapEquiv g H hD x 1 = G.overlapEquiv g H hD y 1) :
    x = y := by
  obtain ⟨hxM,hxP⟩ := mirrorEvenOdd_coefficients g G H hD hRadial hx
  obtain ⟨hyM,hyP⟩ := mirrorEvenOdd_coefficients g G H hD hRadial hy
  apply (G.overlapEquiv g H hD).injective
  funext i
  rcases mirror_exchange_double_orbit i with rfl|rfl|rfl|rfl|hi
  · exact hxy
  · simpa only [mul_one] using (hxM 1).trans (hxy.trans (hyM 1).symm)
  · simpa only [one_mul] using (hxP 1).trans ((congrArg Neg.neg hxy).trans (hyP 1).symm)
  · rw [hxM,hyM]
    simpa only [one_mul] using (hxP 1).trans ((congrArg Neg.neg hxy).trans (hyP 1).symm)
  · have hx' := (hxM i).symm.trans ((congrArg (G.overlapEquiv g H hD x) hi).trans (hxP i))
    have hy' := (hyM i).symm.trans ((congrArg (G.overlapEquiv g H hD y) hi).trans (hyP i))
    linear_combination hx' / 2 - hy' / 2

/-- Once a nonzero physical member has been selected, any projected trial
with the two symmetries lies on that same exact scalar line. -/
theorem mirrorEvenOdd_same_line {x y : G.block g H}
    (hx : MirrorEvenOdd g G H x) (hy : MirrorEvenOdd g G H y) (hyn : y ≠ 0) :
    ∃ a : ℂ, x = a • y := by
  let b := G.overlapEquiv g H hD y 1
  let a := G.overlapEquiv g H hD x 1 / b
  have hb : b ≠ 0 := by
    intro h0
    apply hyn
    have hz : MirrorEvenOdd g G H (0 : G.block g H) := by
      constructor <;> simp
    exact mirrorEvenOdd_coordinate_injective g G H hD hRadial hy hz (by rw [map_zero]; exact h0)
  have ha : MirrorEvenOdd g G H (a • y) := by
    constructor
    · change (Motion.mirror g).pull (a • (y : HeatSpace)) = a • (y : HeatSpace)
      rw [map_smul,hy.1]
    · change (Motion.electrons g.molecule Central.swap).pull (a • (y : HeatSpace)) = -(a • (y : HeatSpace))
      rw [map_smul,hy.2,smul_neg]
  refine ⟨a, mirrorEvenOdd_coordinate_injective g G H hD hRadial hx ha ?_⟩
  rw [map_smul]
  change G.overlapEquiv g H hD x 1 = a * b
  exact (div_mul_cancel₀ _ hb).symm


omit hRadial in
/-- The low projection preserves any exact unitary configuration motion
preserving the molecular Coulomb operator. -/
theorem starProjection_motion [(G.block g H).HasOrthogonalProjection]
    (S : Motion g.molecule) (z : HeatSpace) :
    (G.block g H).starProjection (S.pull z) = S.pull ((G.block g H).starProjection z) := by
  let K := G.block g H
  have : FiniteDimensional ℂ K := G.block_finite g H hD
  let A := G.action g H S
  have hA : Function.Injective A := fun u v huv =>
    Subtype.ext (S.pull.injective (congrArg Subtype.val huv))
  have hS : Function.Surjective A := LinearMap.injective_iff_surjective.1 hA
  let z₀ := K.starProjection z
  let z₁ := z - z₀
  have hz₀ : z₀ ∈ K := K.starProjection_apply_mem z
  have hz₁ : z₁ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal z
  have hHigh : S.pull z₁ ∈ Kᗮ := by
    apply (Submodule.mem_orthogonal _ _).2
    intro x hx
    obtain ⟨y,hy⟩ := hS ⟨x,hx⟩
    have he : S.pull (y : HeatSpace) = x := congrArg Subtype.val hy
    rw [← he, S.pull.inner_map_map]
    exact hz₁ _ y.property
  apply Submodule.eq_starProjection_of_mem_orthogonal' (S.preserves H _ hz₀) hHigh
  rw [← map_add]
  congr 1
  exact (add_sub_cancel _ _).symm

omit hRadial in
/-- The low projection of a trial with the two physical symmetries lies on
the same fixed-spin line. -/
theorem starProjection_mirrorEvenOdd [(G.block g H).HasOrthogonalProjection]
    {z : HeatSpace} (hm : (Motion.mirror g).pull z = z)
    (hp : (Motion.electrons g.molecule Central.swap).pull z = -z) :
    MirrorEvenOdd g G H ⟨(G.block g H).starProjection z,
      (G.block g H).starProjection_apply_mem z⟩ := by
  constructor
  · change (Motion.mirror g).pull ((G.block g H).starProjection z) = (G.block g H).starProjection z
    rw [← starProjection_motion g G H hD, hm]
  · change (Motion.electrons g.molecule Central.swap).pull ((G.block g H).starProjection z) = _
    rw [← starProjection_motion g G H hD, hp, map_neg]

end MolecularGround.Fractional.Trimer.LocalizedGap
