module

public import MolecularGround.Analysis.HardyBounded
public import MolecularGround.Analysis.LocalH1

/-!
# Derivatives of higher order

`HasDerivatives P k f` says that `f` has weak derivatives up to the order `k`, that those of the
order `k` have the property `P`, and that those of lower order are bounded and in `L²`. Products
obey the product rule (`HasDerivatives.bilin`), and the gradient of a function in `H²` has as many
derivatives as its Laplacian (`HasDerivatives.gradient`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public section

namespace MolecularGround

variable {F F₁ F₂ F₃ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃] [CompleteSpace F₃] {S : Set R3}
  {Q : (R3 → F) → Prop}

/-- `f` has weak derivatives up to the order `k`. The derivatives of the order `k` have the property
`P`, and those of lower order are bounded and in `L²`. -/
def HasDerivatives {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (P : (R3 → F) → Prop) :
    ℕ → (R3 → F) → Prop
  | 0, f => P f
  | k + 1, f => MemLp f ∞ volume ∧ ∃ g, HasH1Gradient f g ∧ ∀ i, HasDerivatives P k (g i)

namespace HasDerivatives

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P Q : (R3 → E) → Prop}

lemma mono (hPQ : ∀ f, P f → Q f) : ∀ {k} {f : R3 → E}, HasDerivatives P k f → HasDerivatives Q k f
  | 0, f, h => hPQ f h
  | _ + 1, _, ⟨h, g, hg, hk⟩ => ⟨h, g, hg, fun i => (hk i).mono hPQ⟩

/-- One more derivative, taken from the property of the derivatives of the highest order. -/
lemma succ_iff : ∀ {k} {f : R3 → E}, HasDerivatives P (k + 1) f ↔
    HasDerivatives (HasDerivatives P 1) k f
  | 0, _ => .rfl
  | k + 1, f => by
    refine and_congr_right fun _ => exists_congr fun g => and_congr_right fun _ =>
      forall_congr' fun i => ?_
    exact succ_iff (k := k)

lemma of_succ : ∀ {k} {f : R3 → E}, HasDerivatives (IsHardyBounded S) (k + 1) f →
    HasDerivatives (IsHardyBounded S) k f
  | 0, _, ⟨h, _, hg, _⟩ => .of_memLp_top h hg.memLp
  | _ + 1, _, ⟨h, g, hg, hk⟩ => ⟨h, g, hg, fun i => of_succ (hk i)⟩

end Normed

omit [CompleteSpace F] in
lemma add : ∀ {k} {f f' : R3 → F}, HasDerivatives (IsHardyBounded S) k f →
    HasDerivatives (IsHardyBounded S) k f' → HasDerivatives (IsHardyBounded S) k fun x => f x + f' x
  | 0, _, _, h, h' => IsHardyBounded.add h h'
  | _ + 1, _, _, ⟨h, _, hg, hk⟩, ⟨h', _, hg', hk'⟩ =>
    ⟨h.add h', _, hg.add hg', fun i => (hk i).add (hk' i)⟩

/-- **The product rule**, for a bilinear map of two functions with derivatives up to the order `k`.
One of them is bounded. -/
lemma bilin (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) : ∀ {k} {f : R3 → F₁} {f' : R3 → F₂},
    MemLp f ∞ volume ∨ MemLp f' ∞ volume → HasDerivatives (IsHardyBounded S) k f →
    HasDerivatives (IsHardyBounded S) k f' →
    HasDerivatives (IsHardyBounded S) k fun x => B (f x) (f' x)
  | 0, _, _, .inl h, _, h' => IsHardyBounded.bilin B h h'
  | 0, _, _, .inr h', h, _ => IsHardyBounded.bilin B.flip h' h
  | _ + 1, _, _, _, h, h' => by
    have h1 := h.of_succ
    have h1' := h'.of_succ
    obtain ⟨h, g, hg, hk⟩ := h
    obtain ⟨h', g', hg', hk'⟩ := h'
    refine ⟨memLp_bilin B h h', _, ⟨memLp_bilin B h hg'.memLp, fun i =>
      (memLp_bilin B h (hg'.memLp_gradient i)).add (memLp_bilin B.flip h' (hg.memLp_gradient i)),
      ?_⟩, fun i => (bilin B (.inl h) h1 (hk' i)).add (bilin B (.inr h') (hk i) h1')⟩
    exact fun η hη => HasWeakGradientOn.bilin isOpen_univ B (fun η hη _ => hg.weak η hη)
      (.of_memLp hg.memLp) (fun i => .of_memLp (hg.memLp_gradient i))
      (fun η hη _ => hg'.weak η hη) (.of_memLp hg'.memLp)
      (fun i => .of_memLp (hg'.memLp_gradient i)) η hη (Set.subset_univ _)

lemma of_isTest {ζ : R3 → ℝ} (hζ : IsTest ζ) : ∀ k, HasDerivatives (IsHardyBounded S) k ζ
  | 0 => .of_hasH1Gradient hζ.hasH1Gradient
  | k + 1 => ⟨hζ.smooth.continuous.memLp_top_of_hasCompactSupport hζ.compact _, _,
      hζ.hasH1Gradient, fun i => of_isTest (hζ.partialDeriv i) k⟩

end HasDerivatives

/-- The partial derivatives of a function in `H²` solve the differentiated equation. -/
lemma HasH2Laplacian.gradient {w : R3 → F} {g : Fin 3 → R3 → F} {l : R3 → F}
    {dl : Fin 3 → R3 → F} (h : HasH2Laplacian w g l) (hl : HasH1Gradient l dl) (a : Fin 3) :
    ∃ h, HasH2Laplacian (g a) h (dl a) := by
  obtain ⟨u, H, hu, -⟩ := h.exists_testLimit
  refine ⟨H a, hu.hasH1Gradient_gradient a, hl.memLp_gradient a, fun η hη => ?_⟩
  rw [h.integral_laplacian_smul hη a, hl.weak η hη a, neg_neg]

/-- **Derivatives from the equation.** If the Laplacian has derivatives up to the order `k`, then so
does the gradient, with the property `Q` for the highest order if that is true for `k = 0`. -/
lemma HasDerivatives.gradient (hQ : ∀ w g l, HasH2Laplacian w g l → IsHardyBounded S l →
    ∀ a, Q (g a)) : ∀ {k} {w : R3 → F} {g : Fin 3 → R3 → F} {l : R3 → F}, HasH2Laplacian w g l →
    HasDerivatives (IsHardyBounded S) k l → ∀ a, HasDerivatives Q k (g a)
  | 0, w, g, l, h, hl, a => hQ w g l h hl a
  | _ + 1, w, g, l, h, ⟨hl, dl, hdl, hk⟩, a => by
    obtain ⟨C, hC⟩ := h.exists_gradient_le
      (IsHardyBounded.of_memLp_top hl hdl.memLp).isPotentialBounded
    obtain ⟨H, hH⟩ := h.gradient hdl a
    exact ⟨memLp_top_of_bound (h.hasH1Gradient.memLp_gradient a).aestronglyMeasurable C (hC a), H,
      hH.hasH1Gradient, HasDerivatives.gradient hQ hH (hk a)⟩

end MolecularGround
