module

public import MolecularGround.Analysis.LocalDerivativeEquation
public import MolecularGround.Analysis.SecondOrder
public import MolecularGround.Analysis.Factors

/-!
# Sobolev orders and local elliptic bootstrapping

The global predicate uses iterated weak derivatives in L², with no boundedness assumption.
Multiplication by a compact smooth coefficient preserves every finite order.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {u l : EuclideanSpace ℝ ι → ℂ} {g : ι → EuclideanSpace ℝ ι → ℂ}

lemma HasH1Gradient.mul_complex_test (h : HasH1Gradient u g)
    {W : EuclideanSpace ℝ ι → ℂ} (hW : IsTest W) :
    HasH1Gradient (fun x => W x * u x)
      (fun i x => W x * g i x + partialDeriv i W x * u x) := by
  let A := fun x => (W x).re
  let B := fun x => (W x).im
  let J := ContinuousLinearMap.mul ℝ ℂ Complex.I
  have hA : IsTest A := ⟨Complex.reCLM.contDiff.comp hW.smooth,
    hW.compact.comp_left (map_zero Complex.reCLM)⟩
  have hB : IsTest B := ⟨Complex.imCLM.contDiff.comp hW.smooth,
    hW.compact.comp_left (map_zero Complex.imCLM)⟩
  have h1 := (h.mul hA.isBoundedSmooth_of_compact).add
    ((h.clm J).mul hB.isBoundedSmooth_of_compact)
  have hWsplit (x : EuclideanSpace ℝ ι) : (A x : ℂ) + (B x : ℂ)*Complex.I = W x :=
    Complex.re_add_im (W x)
  have hderA (i : ι) (x : EuclideanSpace ℝ ι) :
      partialDeriv i A x = (partialDeriv i W x).re := by
    have hh := Complex.reCLM.hasFDerivAt.comp x
      ((hW.smooth.differentiable (by simp)) x).hasFDerivAt
    change HasFDerivAt A _ x at hh
    simp [partialDeriv,hh.fderiv,A]
  have hderB (i : ι) (x : EuclideanSpace ℝ ι) :
      partialDeriv i B x = (partialDeriv i W x).im := by
    have hh := Complex.imCLM.hasFDerivAt.comp x
      ((hW.smooth.differentiable (by simp)) x).hasFDerivAt
    change HasFDerivAt B _ x at hh
    simp [partialDeriv,hh.fderiv,B]
  have hJ (z : ℂ) : J z = Complex.I*z := rfl
  have e1 : (fun x => A x • u x+B x • J (u x)) = fun x => W x * u x := by
    funext x
    rw [← hWsplit x]
    simp only [Complex.real_smul,hJ]
    ring
  have e2 : (fun i x => mulGradient A u g i x + mulGradient B (fun x => J (u x))
        (fun i x => J (g i x)) i x) =
      fun i x => W x * g i x + partialDeriv i W x * u x := by
    funext i x
    simp only [mulGradient,hderA,hderB,Complex.real_smul,hJ]
    calc
      _ = ((A x : ℂ) + (B x : ℂ)*Complex.I)*g i x +
        (((partialDeriv i W x).re : ℂ) + ((partialDeriv i W x).im : ℂ)*Complex.I)*u x := by ring
      _ = _ := by rw [hWsplit,Complex.re_add_im]
  rw [e1,e2] at h1
  exact h1

/-- Weak derivatives of every order up to k in L². -/
def HasSobolevOrder : ℕ → (EuclideanSpace ℝ ι → ℂ) → Prop
  | 0, f => MemLp f 2 volume
  | k+1, f => ∃ g, HasH1Gradient f g ∧ ∀ i, HasSobolevOrder k (g i)

namespace HasSobolevOrder

lemma memLp : ∀ {k : ℕ} {f : EuclideanSpace ℝ ι → ℂ}, HasSobolevOrder k f → MemLp f 2 volume
  | 0, _, h => h
  | _+1, _, ⟨_, hg, _⟩ => hg.memLp

lemma of_succ : ∀ {k : ℕ} {f : EuclideanSpace ℝ ι → ℂ}, HasSobolevOrder (k+1) f → HasSobolevOrder k f
  | 0, _, h => h.memLp
  | _+1, _, ⟨g,hg,hk⟩ => ⟨g,hg,fun i => of_succ (hk i)⟩

lemma add : ∀ {k : ℕ} {f v : EuclideanSpace ℝ ι → ℂ},
    HasSobolevOrder k f → HasSobolevOrder k v → HasSobolevOrder k (f+v)
  | 0, _, _, hf, hv => MemLp.add hf hv
  | _+1, _, _, ⟨g,hg,hk⟩, ⟨dg,hdg,hdk⟩ =>
      ⟨g+dg,hg.add hdg,fun i => add (hk i) (hdk i)⟩

lemma const_smul : ∀ {k : ℕ} {f : EuclideanSpace ℝ ι → ℂ},
    HasSobolevOrder k f → ∀ c : ℝ, HasSobolevOrder k (c • f)
  | 0, _, h, c => MemLp.const_smul h c
  | _+1, _, ⟨g,hg,hk⟩, c => ⟨c • g,hg.const_smul c,fun i => const_smul (hk i) c⟩

lemma sum {κ : Type*} (s : Finset κ) {f : κ → EuclideanSpace ℝ ι → ℂ} {k : ℕ}
    (h : ∀ i ∈ s, HasSobolevOrder k (f i)) : HasSobolevOrder k (∑ i ∈ s, f i) := by
  classical
  have hz : ∀ k : ℕ, HasSobolevOrder k (0 : EuclideanSpace ℝ ι → ℂ) := by
    intro k
    induction k with
    | zero => exact MemLp.zero
    | succ k ih =>
      exact ⟨0,⟨MemLp.zero,fun i => MemLp.zero,fun η hη i => by simp⟩,fun i => ih⟩
  induction s using Finset.induction_on with
  | empty => simpa using hz k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma mul_test : ∀ {k : ℕ} {f W : EuclideanSpace ℝ ι → ℂ},
    HasSobolevOrder k f → IsTest W → HasSobolevOrder k (fun x => W x * f x)
  | 0, f, W, h, hW =>
      (hW.smooth.continuous.memLp_top_of_hasCompactSupport hW.compact _).mul h
  | _+1, f, W, ⟨g,hg,hk⟩, hW => by
      refine ⟨_, hg.mul_complex_test hW,fun i => ?_⟩
      exact (mul_test (hk i) hW).add (mul_test (of_succ ⟨g,hg,hk⟩) (hW.partialDeriv i))

/-- Multiplication by a compact real smooth function. -/
lemma smul_test {k : ℕ} {f : EuclideanSpace ℝ ι → ℂ}
    (h : HasSobolevOrder k f) {a : EuclideanSpace ℝ ι → ℝ} (ha : IsTest a) :
    HasSobolevOrder k (fun x => a x • f x) := by
  have ha' : IsTest (fun x => (a x : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp ha.smooth,ha.compact.comp_left (map_zero Complex.ofRealCLM)⟩
  exact h.mul_test ha'

end HasSobolevOrder

/-- Global H² gives H¹ of each component of its gradient; if the source also has a weak
gradient, differentiation preserves the H² domain. -/
lemma HasH2Laplacian.gradient_h2 {dl : ι → EuclideanSpace ℝ ι → ℂ}
    (h : HasH2Laplacian u g l) (hl : HasH1Gradient l dl) (i : ι) :
    ∃ H, HasH2Laplacian (g i) H (dl i) := by
  obtain ⟨v,H,hv,-⟩ := h.exists_testLimit
  refine ⟨H i,hv.hasH1Gradient_gradient i,hl.memLp_gradient i,fun η hη => ?_⟩
  exact (HasWeakLaplacianIn.weak_gradient (Ω := Set.univ) (u := u) (l := l)
    (fun ψ hψ _ => h.weak ψ hψ) h.hasH1Gradient hl i) η hη (Set.subset_univ _)

/-- The global elliptic two-derivative gain. No coefficient smoothness hypothesis is hidden. -/
theorem HasH2Laplacian.sobolev_gain (h : HasH2Laplacian u g l) :
    ∀ k : ℕ, HasSobolevOrder k l → HasSobolevOrder (k+2) u := by
  intro k
  induction k generalizing u g l with
  | zero =>
    intro hl
    obtain ⟨v,H,hv,-⟩ := h.exists_testLimit
    exact ⟨g,h.hasH1Gradient,fun i =>
      ⟨H i,hv.hasH1Gradient_gradient i,fun j => (hv.hasH1Gradient_gradient i).memLp_gradient j⟩⟩
  | succ k ih =>
    rintro ⟨dl,hdl,hdk⟩
    refine ⟨g,h.hasH1Gradient,fun i => ?_⟩
    obtain ⟨H,hH⟩ := h.gradient_h2 hdl i
    exact ih hH (hdk i)

end MolecularGround
