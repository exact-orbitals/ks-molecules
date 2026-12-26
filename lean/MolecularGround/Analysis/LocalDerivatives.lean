module

public import MolecularGround.Analysis.HigherDerivatives

/-!
# Derivatives of all orders on an open set

`HasDerivativesOn Ω S k f` says that every cutoff of `f` in `Ω` has derivatives up to the order `k`.
Let `Δu = r` on `Ω`, where `r` has as many derivatives as `∇u`. If `∇u` is locally bounded with
derivatives in `L²`, then it has derivatives of all orders (`IsLocalH1.hasDerivativesOn`). An order
is won in two steps. The equation gives one more derivative in `L²`, so the derivatives of the
highest order are in `H¹`, and Hardy's inequality applies to them. Then the equation is used again,
and the next derivatives are bounded.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff Laplacian

@[expose] public section

namespace MolecularGround

variable {F F₁ F₂ F₃ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃] [CompleteSpace F₃] {S Ω : Set R3} {k : ℕ}

/-- Every cutoff of `f` in `Ω` has derivatives up to the order `k`. -/
def HasDerivativesOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω S : Set R3) (k : ℕ)
    (f : R3 → F) : Prop :=
  ∀ ζ : R3 → ℝ, IsTest ζ → tsupport ζ ⊆ Ω →
    HasDerivatives (IsHardyBounded S) k fun x => ζ x • f x

namespace HasDerivativesOn

omit [CompleteSpace F] in
lemma of_succ {f : R3 → F} (h : HasDerivativesOn Ω S (k + 1) f) : HasDerivativesOn Ω S k f :=
  fun ζ hζ hs => (h ζ hζ hs).of_succ

omit [CompleteSpace F] in
lemma add {f f' : R3 → F} (h : HasDerivativesOn Ω S k f) (h' : HasDerivativesOn Ω S k f') :
    HasDerivativesOn Ω S k fun x => f x + f' x := fun ζ hζ hs => by
  simpa only [smul_add] using (h ζ hζ hs).add (h' ζ hζ hs)

lemma bilin (hΩ : IsOpen Ω) (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : R3 → F₁} {f' : R3 → F₂}
    (hf : LocallyMemLp Ω f ∞) (h : HasDerivativesOn Ω S k f) (h' : HasDerivativesOn Ω S k f') :
    HasDerivativesOn Ω S k fun x => B (f x) (f' x) := fun ζ hζ hs => by
  obtain ⟨ψ, hψ, hs', -, V, -, hV, hV1⟩ := exists_cutoff_eq_one hΩ hζ.compact.isCompact hs
  have h1 := (h ζ hζ hs).bilin B (.inl (hf.memLp_smul hζ.smooth.continuous hζ.compact hs))
    (h' ψ hψ hs')
  convert h1 using 2 with x
  by_cases hx : ζ x = 0
  · simp [hx]
  · simp [hV1 x (hV (subset_tsupport _ hx))]

lemma of_contDiffOn (hΩ : IsOpen Ω) {c : R3 → ℝ} (hc : ContDiffOn ℝ ∞ c Ω) :
    HasDerivativesOn Ω S k c := fun ζ hζ hs => by
  refine .of_isTest ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hζ.compact.smul_right⟩ k
  by_cases hx : x ∈ tsupport ζ
  · exact hζ.smooth.contDiffAt.smul (hc.contDiffAt (hΩ.mem_nhds (hs hx)))
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp [hy])

lemma clm (hΩ : IsOpen Ω) (L : F₁ →L[ℝ] F₂) {f : R3 → F₁} (h : HasDerivativesOn Ω S k f) :
    HasDerivativesOn Ω S k fun x => L (f x) := by
  have h1 := bilin (F₁ := ℝ) hΩ ((ContinuousLinearMap.lsmul ℝ ℝ).flip.comp L).flip
    (.of_continuousOn continuousOn_const) (of_contDiffOn (c := fun _ => 1) hΩ contDiffOn_const) h
  simpa using h1

omit [CompleteSpace F] in
/-- One more derivative. -/
lemma succ {u : R3 → F} {du : Fin 3 → R3 → F} (hu : IsLocalH1 Ω u du) : ∀ {k},
    (∀ a, HasDerivativesOn Ω S k (du a)) → HasDerivativesOn Ω S (k + 1) u := by
  have h0 : HasDerivativesOn Ω S 0 u := fun ζ hζ hs => .of_memLp_top
    (hu.bounded.memLp_smul hζ.smooth.continuous hζ.compact hs)
    (hu.memLp_two.memLp_smul hζ.smooth.continuous hζ.compact hs)
  have h1 : ∀ {k}, HasDerivativesOn Ω S k u → (∀ a, HasDerivativesOn Ω S k (du a)) →
      HasDerivativesOn Ω S (k + 1) u := fun h h' ζ hζ hs =>
    ⟨hu.bounded.memLp_smul hζ.smooth.continuous hζ.compact hs, _,
      hu.weak.hasH1Gradient_smul hu.memLp_two hu.gradient hζ hs, fun i => (h' i ζ hζ hs).add
        (h _ (hζ.partialDeriv i) ((tsupport_partialDeriv ζ i).trans hs))⟩
  intro k
  induction k with
  | zero => exact h1 h0
  | succ k ih => exact fun h => h1 (ih fun a => (h a).of_succ) h

end HasDerivativesOn

omit [CompleteSpace F] in
/-- A function in `H¹` with its gradient in `H¹` is in `H²`. -/
lemma HasH1Gradient.hasH2Laplacian {w : R3 → F} {g : Fin 3 → R3 → F} {h : Fin 3 → Fin 3 → R3 → F}
    (hw : HasH1Gradient w g) (hg : ∀ a, HasH1Gradient (g a) (h a)) :
    HasH2Laplacian w g fun x => ∑ a, h a a x := by
  refine ⟨hw, memLp_finsetSum _ fun a _ => (hg a).memLp_gradient a, fun η hη => ?_⟩
  have h1 : ∀ x, Δ η x • w x = ∑ a, partialDeriv a (partialDeriv a η) x • w x := fun x => by
    rw [laplacian_eq_sum_partialDeriv hη.smooth, Finset.sum_smul]
  simp only [h1, Finset.smul_sum]
  rw [integral_finsetSum _ fun a _ => L2Limit.integrable_smul
      ((hη.partialDeriv a).partialDeriv a).memLp hw.memLp,
    integral_finsetSum _ fun a _ => L2Limit.integrable_smul hη.memLp ((hg a).memLp_gradient a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hw.weak _ (hη.partialDeriv a), (hg a).weak η hη a, neg_neg]

omit [CompleteSpace F] in
lemma HasH2Laplacian.congr_laplacian {w : R3 → F} {g : Fin 3 → R3 → F} {l l' : R3 → F}
    (h : HasH2Laplacian w g l) (hl : l' =ᵐ[volume] l) : HasH2Laplacian w g l' :=
  ⟨h.hasH1Gradient, h.memLp_laplacian.ae_eq hl.symm, fun η hη => by
    rw [h.weak η hη]
    exact integral_congr_ae (hl.mono fun x hx => by simp only [hx])⟩

/-- **Derivatives of all orders.** Let `Δu = r` on `Ω`, where `r` has derivatives up to the order
`k` whenever `∇u` has them. If `∇u` is locally bounded with derivatives in `L²`, then it has
derivatives of all orders. -/
theorem IsLocalH1.hasDerivativesOn {u : R3 → F} {du : Fin 3 → R3 → F}
    {ddu : Fin 3 → Fin 3 → R3 → F} (hu : IsLocalH1 Ω u du) (hdu : ∀ a, IsLocalH1 Ω (du a) (ddu a))
    {r : R3 → F} (hr : ∀ᵐ x, x ∈ Ω → ∑ a, ddu a a x = r x)
    (hrk : ∀ S k, (∀ a, HasDerivativesOn Ω S k (du a)) → HasDerivativesOn Ω S k r) :
    ∀ k a, HasDerivativesOn Ω ∅ k (du a) := by
  -- the equation for a cutoff of `u`
  have hG : ∀ ζ : R3 → ℝ, IsTest ζ → tsupport ζ ⊆ Ω → HasH2Laplacian (fun x => ζ x • u x)
      (fun a x => ζ x • du a x + partialDeriv a ζ x • u x) fun x => ζ x • r x +
        ((∑ a, partialDeriv a ζ x • du a x) + ((∑ a, partialDeriv a ζ x • du a x) +
          ∑ a, partialDeriv a (partialDeriv a ζ) x • u x)) := fun ζ hζ hs => by
    have h1 : ∀ a, tsupport (partialDeriv a ζ) ⊆ Ω := fun a => (tsupport_partialDeriv ζ a).trans hs
    have h2 := (hu.weak.hasH1Gradient_smul hu.memLp_two hu.gradient hζ hs).hasH2Laplacian
      (h := fun a i x => ζ x • ddu a i x + partialDeriv i ζ x • du a x +
        (partialDeriv a ζ x • du i x + partialDeriv i (partialDeriv a ζ) x • u x))
      fun a => ((hdu a).weak.hasH1Gradient_smul (hdu a).memLp_two (hdu a).gradient hζ hs).add
        (hu.weak.hasH1Gradient_smul hu.memLp_two hu.gradient (hζ.partialDeriv a) (h1 a))
    refine h2.congr_laplacian ?_
    filter_upwards [hr] with x hx
    have h3 : ζ x • r x = ζ x • ∑ a, ddu a a x := by
      by_cases h4 : ζ x = 0
      · simp [h4]
      · rw [hx (hs (subset_tsupport _ h4))]
    rw [h3, Finset.smul_sum]
    simp only [Finset.sum_add_distrib]
    abel
  have key : ∀ (S : Set R3) (k : ℕ) {Q : (R3 → F) → Prop},
      (∀ (w : R3 → F) (g : Fin 3 → R3 → F) (l : R3 → F), HasH2Laplacian w g l →
        IsHardyBounded S l → ∀ a, Q (g a)) → (∀ a, HasDerivativesOn Ω S k (du a)) →
      ∀ ζ, IsTest ζ → tsupport ζ ⊆ Ω →
        ∀ a, HasDerivatives Q k fun x => ζ x • du a x + partialDeriv a ζ x • u x :=
    fun S k Q hQ h (ζ : R3 → ℝ) hζ hs => by
      have h1 : ∀ a, tsupport (partialDeriv a ζ) ⊆ Ω := fun a =>
        (tsupport_partialDeriv ζ a).trans hs
      have h2 := fun a => h a _ (hζ.partialDeriv a) (h1 a)
      have h3 := fun a => (HasDerivativesOn.succ hu h).of_succ _
        ((hζ.partialDeriv a).partialDeriv a) ((tsupport_partialDeriv _ a).trans (h1 a))
      refine HasDerivatives.gradient hQ (hG ζ hζ hs) ((hrk S k h ζ hζ hs).add ?_)
      simp only [Fin.sum_univ_three]
      exact (((h2 0).add (h2 1)).add (h2 2)).add
        ((((h2 0).add (h2 1)).add (h2 2)).add (((h3 0).add (h3 1)).add (h3 2)))
  -- the term with a derivative of the cutoff
  have hsub : ∀ {S k}, HasDerivativesOn Ω S k u → (∀ ζ, IsTest ζ → tsupport ζ ⊆ Ω → ∀ a,
      HasDerivatives (IsHardyBounded S) k fun x => ζ x • du a x + partialDeriv a ζ x • u x) →
      ∀ a, HasDerivativesOn Ω S k (du a) := fun h h' a ζ hζ hs => by
    have h1 := (h' ζ hζ hs a).add (h (fun x => -partialDeriv a ζ x)
      ⟨(hζ.partialDeriv a).smooth.neg, (hζ.partialDeriv a).compact.neg⟩
      ((tsupport_neg _).trans_subset ((tsupport_partialDeriv ζ a).trans hs)))
    simpa only [neg_smul, add_neg_cancel_right] using h1
  have h0 : ∀ k a, HasDerivativesOn Ω ∅ (k + 1) (du a) := by
    intro k
    induction k with
    | zero => exact fun a => .succ (hdu a) fun b ζ hζ hs =>
        ⟨((hdu a).gradient b).memLp_smul hζ.smooth.continuous hζ.compact hs, 0, by simp⟩
    | succ k ih =>
      have h1 : ∀ a, HasDerivativesOn Ω Set.univ (k + 1) (du a) := by
        refine hsub (.succ hu fun a ζ hζ hs => (HasDerivatives.succ_iff.1 (ih a ζ hζ hs)).mono
          fun f ⟨_, g, hg, _⟩ => .of_hasH1Gradient hg) (key ∅ (k + 1) (fun w g l h _ a => ?_) ih)
        obtain ⟨_, _, hu, -⟩ := h.exists_testLimit
        exact .of_hasH1Gradient (hu.hasH1Gradient_gradient a)
      refine hsub (.succ hu ih) fun ζ hζ hs a => HasDerivatives.succ_iff.2
        (key Set.univ (k + 1) (fun w g l h hl a => ?_) h1 ζ hζ hs a)
      obtain ⟨C, hC⟩ := h.exists_gradient_le hl.isPotentialBounded
      obtain ⟨_, H, hu, -⟩ := h.exists_testLimit
      exact ⟨memLp_top_of_bound (h.hasH1Gradient.memLp_gradient a).aestronglyMeasurable C (hC a), _,
        hu.hasH1Gradient_gradient a, fun i => ⟨hu.hasH1Gradient_gradient a |>.memLp_gradient i, 0,
          by simp⟩⟩
  exact fun k a => (h0 k a).of_succ

end MolecularGround
