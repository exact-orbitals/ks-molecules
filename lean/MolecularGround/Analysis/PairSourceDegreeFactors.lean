module
public import MolecularGround.Analysis.PairSystemIndices
open MeasureTheory Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

/-- A polynomial in the second electron with the first held fixed is a
degree-zero source factor of the first electron. -/
lemma pair_staying_multipole_isSplit {m : ℕ} {C : Set (Config m)}
    (hC : IsDirectionCone C) {X : Config m} (hX : X∈C) (h : ℕ) (i : Fin m) :
    IsSplit ({0}ᶜ : Set (Config 1)) 0
      (fun _ V : Config 1 => (multipole h (pos X i) (pos V 0):ℂ)) := by
  have hs : IsSplit (q:=1) C (-(h+1)) (fun Y V => (multipole h (pos Y i) (pos V 0):ℂ)) :=
    IsSplit.multipole hC h i (continuous_pos 0) (C:=1) fun y => by
      linarith [norm_pos_le y 0]
  obtain ⟨hg,K,hK,p,hP⟩ := hs.fixed_polynomial_bound hX
  have hf : HasDegree ({0}ᶜ : Set (Config 1)) (fun _ => (1:ℝ)) 0 := by
    intro l U hU
    simp
  simpa using IsSplit.of_product (C:=({0}ᶜ:Set (Config 1))) (fun _ => (1:ℝ))
    (fun V : Config 1 => (multipole h (pos X i) (pos V 0):ℂ)) contDiffOn_const hf hg ⟨K,p,hP⟩

/-- For a fixed outer position the first part of the pair multipole is a smooth homogeneous polynomial
in the electron that leaves next. -/
lemma pair_leaving_multipole_isSplit {m : ℕ} (X : Config m) (h : ℕ) (i : Fin m)
    (hs : ContDiff ℝ ∞ (multipole h (pos X i)))
    (hh : ∀ t : ℝ, 0 < t → ∀ z, multipole h (pos X i) (t • z)=t^h*multipole h (pos X i) z) :
    IsSplit ({0}ᶜ : Set (Config 1)) h
      (fun U _ : Config 1 => (multipole h (pos X i) (pos U 0):ℂ)) := by
  have hf : HasDegree ({0}ᶜ : Set (Config 1))
      (fun U => multipole h (pos X i) (pos U 0)) h := by
    intro l U hU
    change multipole h (pos X i) (pos (Real.exp l • U) 0) = _
    rw [show pos (Real.exp l • U) 0 = Real.exp l • pos U 0 from (posL 0).map_smul _ _,
      hh _ (Real.exp_pos _) _,Real.exp_nat_mul,smul_eq_mul]
  have hcont : ContDiffOn ℝ ∞ (fun U : Config 1 => multipole h (pos X i) (pos U 0))
        ({0}ᶜ : Set (Config 1)) := (hs.comp (posL 0).contDiff).contDiffOn
  simpa [Complex.real_smul] using IsSplit.of_product (C:=({0}ᶜ:Set (Config 1)))
    (fun U => multipole h (pos X i) (pos U 0)) (fun _ : Config 1 => (1:ℂ))
    hcont hf continuous_const ⟨1,0,by simp⟩

/-- If the multipole at a fixed first variable is smooth and homogeneous, its parts of fixed degree are
factors of the kind that the expansion on a cone needs. -/
lemma Molecule.pairMultipoleDegree_isSplit (mol : Molecule) {m : ℕ} {C : Set (Config m)}
    (hC : IsDirectionCone C) {X : Config m} (hX : X∈C) (h k : ℕ)
    (hs : ∀ i, ContDiff ℝ ∞ (multipole h (pos X i)))
    (hh : ∀ i (t : ℝ), 0 < t → ∀ z, multipole h (pos X i) (t • z)=t^h*multipole h (pos X i) z) :
    IsSplit ({0}ᶜ : Set (Config 1)) k
      (fun U V : Config 1 => (mol.pairMultipoleDegree h k X U V:ℂ)) := by
  have hl : IsSplit ({0}ᶜ : Set (Config 1)) k (fun U _ : Config 1 =>
      (if k=h then (∑ i : Fin m,multipole h (pos X i) (pos U 0):ℝ) else 0:ℂ)) := by
    by_cases he : k=h
    · subst k
      simp only [if_pos rfl]
      push_cast
      exact IsSplit.sum fun i => pair_leaving_multipole_isSplit X h i (hs i) (hh i)
    · simpa only [if_neg he,Complex.ofReal_zero] using
        (IsSplit.zero (m:=1) (q:=1) (C:=({0}ᶜ:Set (Config 1))) (κ:=(k:ℝ)))
  have hr : IsSplit ({0}ᶜ : Set (Config 1)) k (fun _ V : Config 1 =>
      (if k=0 then
        ∑ i : Fin m,(multipole h (pos X i) (pos V 0) -
          ∑ a,mol.charge a * multipole h (pos X i) (mol.position a)) +
        if h=0 then ∑ i : Fin m,∑ j : Fin m,if i < j then 1/dist (pos X i) (pos X j) else 0 else 0
      else (0:ℝ):ℂ)) := by
    by_cases he : k=0
    · subst k
      simp only [if_pos rfl,Nat.cast_zero]
      push_cast
      simp only [sub_eq_add_neg]
      refine (IsSplit.sum fun i => (pair_staying_multipole_isSplit hC hX h i).add
        (IsSplit.constant (-∑ a,mol.charge a * (multipole h (pos X i) (mol.position a):ℂ)))).add ?_
      exact IsSplit.constant _
    · simpa only [if_neg he,Complex.ofReal_zero] using
        (IsSplit.zero (m:=1) (q:=1) (C:=({0}ᶜ:Set (Config 1))) (κ:=(k:ℝ)))
  convert hl.add hr using 1
  funext U V
  unfold Molecule.pairMultipoleDegree
  split_ifs <;> simp [Complex.ofReal_add]

end MolecularGround

namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}

/-- The part of fixed degree of the source has the factors that the expansion on a cone needs. -/
lemma sourceDegree_isFactor (A : PairConeInitial mol D L C) (hC : IsDirectionCone C)
    (j i : ℕ) (l : ℝ) {X : Config m} (hX : X∈C) (a : Fin (A.F i).size) (k : ℕ) :
    IsSourceFactor ({0}ᶜ : Set (Config 1)) k (A.sourceDegree j i l X a k) := by
  have hs (r : Fin m) := multipole_snd_smooth_homogeneous (j-i-1)
    ((hC.separated X hX).1 r)
  have hM := mol.pairMultipoleDegree_isSplit hC hX (j-i-1) k (fun r => (hs r).1)
    (fun r t ht z => (hs r).2.1 t z)
  have hD : IsSplit (q:=1) ({0}ᶜ : Set (Config 1)) k (fun _ _ =>
      if k=0 then tagDifferential D (j-i) (A.termCoordinate i l X a) X else 0) := by
    split_ifs with he
    · subst k
      simpa only [Nat.cast_zero] using (IsSplit.constant (m:=1) (q:=1) (C:=({0}ᶜ:Set (Config 1))) (tagDifferential D (j-i) (A.termCoordinate i l X a) X))
    · exact IsSplit.zero
  have h1 := (hM.const_mul (A.termCoordinate i l X a X)).add hD
  have h2 := h1.const_mul ((-(A.amplitude j l X)⁻¹:ℝ):ℂ)
  apply IsSplit.to_isSourceFactor
  convert h2 using 1
  funext U V
  simp only [sourceDegree,Complex.real_smul]
  rw [mul_comm ((mol.pairMultipoleDegree (j-i-1) k X U V:ℝ):ℂ)]

end PairConeInitial
end MolecularGround
