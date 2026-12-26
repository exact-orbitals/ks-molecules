module

public import MolecularGround.Analysis.Compactness
public import MolecularGround.Analysis.MinimizerEquation

/-!
# Localized solutions with spin

A localized solution without symmetry for at most two electrons is a component of an antisymmetric
wave function: the electrons get different spins.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace MolecularGround

lemma permute_comp {n : ℕ} (π τ : Equiv.Perm (Fin n)) (x : Config n) :
    permute π (permute τ x) = permute (τ*π) x := by
  ext q
  rfl

lemma permute_one {n : ℕ} (x : Config n) : permute 1 x = x := by
  ext q
  rfl

namespace IsLocalizedSolution

variable {mol : Molecule} {n : ℕ} {L : ℝ} {w : Config n → ℂ}

lemma const_smul (h : IsLocalizedSolution mol L w) (a : ℝ) :
    IsLocalizedSolution mol L (fun x => a • w x) := by
  obtain ⟨g,hg⟩ := h.memH1
  obtain ⟨b,hb,hd⟩ := h.decay
  refine ⟨⟨_,hg.const_smul a⟩,fun η hη => ?_,⟨b,hb,?_⟩⟩
  · simp only [smul_comm _ a,integral_smul,h.equation η hη,smul_zero]
  · have h' := hd.const_smul a
    convert h' using 2 with x
    exact smul_comm _ _ _

lemma zero (mol : Molecule) (n : ℕ) (L : ℝ) :
    IsLocalizedSolution mol L (0 : Config n → ℂ) := by
  refine ⟨⟨0,⟨MemLp.zero,fun i => MemLp.zero,fun η hη i => by simp⟩⟩,
    fun η hη => by simp,⟨1,one_pos,?_⟩⟩
  simpa using (MemLp.zero' : MemLp (fun x : Config n => (0:ℂ)) 2 volume)

lemma permuted (h : IsLocalizedSolution mol L w) (π : Equiv.Perm (Fin n)) :
    IsLocalizedSolution mol L (fun x => w (permute π x)) := by
  obtain ⟨g,hg⟩ := h.memH1
  obtain ⟨b,hb,hd⟩ := h.decay
  have hH := hg.reindex (Equiv.prodCongr π (Equiv.refl (Fin 3))).symm
  refine ⟨⟨fun i x => g ((Equiv.prodCongr π (Equiv.refl (Fin 3))).symm i) (permute π x),?_⟩,
    fun η hη => ?_,⟨b,hb,?_⟩⟩
  · change HasH1Gradient (fun x => w (permute π x)) _
    change HasH1Gradient (fun x => w (permuteL π x))
      (fun i x => g ((Equiv.prodCongr π (Equiv.refl (Fin 3))).symm i) (permuteL π x)) at hH
    simpa only [permuteL_apply] using hH
  · have hη' := isTest_permute π⁻¹ hη
    have he := h.equation _ hη'
    rw [← (measurePreserving_permute π).integral_comp (by
      rw [← funext (permuteL_apply π)]
      exact (permuteL π).toHomeomorph.measurableEmbedding)] at he
    simpa only [Function.comp_apply,hamiltonian_permute π⁻¹ hη.smooth,
      permute_comp, mul_inv_cancel,permute_one] using he
  · have h' := hd.comp_measurePreserving (measurePreserving_permute π)
    have he : (fun x => Real.exp (b * ‖x‖) • w x) ∘ permute π =
      fun x => Real.exp (b*‖x‖) • w (permute π x) := by
      funext x; simp only [Function.comp_apply,norm_permute]
    rwa [he] at h'

end IsLocalizedSolution

/-- Different spins for at most two electrons. -/
def distinctSpins {n : ℕ} (hn : n ≤ 2) : Spins n :=
  fun i => ⟨i.val,i.isLt.trans_le hn⟩

lemma distinctSpins_injective {n : ℕ} (hn : n ≤ 2) :
    Function.Injective (distinctSpins hn) := fun i j h => Fin.ext (congrArg (fun z : Fin 2 => z.val) h)

/-- The antisymmetric wave function with the component `w` for the spins `distinctSpins`. -/
def spinLift {n : ℕ} (hn : n ≤ 2) (w : Config n → ℂ) : Spins n → Config n → ℂ :=
  fun σ x => if h : ∃ π : Equiv.Perm (Fin n), σ = distinctSpins hn ∘ π then
    ((Equiv.Perm.sign h.choose : ℤ) : ℝ) • w (permute h.choose⁻¹ x)
  else 0

lemma spinLift_selected {n : ℕ} (hn : n ≤ 2) (w : Config n → ℂ) :
    spinLift hn w (distinctSpins hn) = w := by
  classical
  funext x
  unfold spinLift
  have he : ∃ π : Equiv.Perm (Fin n), distinctSpins hn = distinctSpins hn ∘ π :=
    ⟨1,rfl⟩
  rw [dif_pos he]
  have hp : he.choose = 1 := by
    apply Equiv.ext
    intro i
    apply distinctSpins_injective hn
    exact (congrFun he.choose_spec i).symm
  rw [hp,inv_one,permute_one,Equiv.Perm.sign_one]
  norm_num

lemma spinLift_antisymmetric {n : ℕ} (hn : n ≤ 2) (w : Config n → ℂ) :
    IsAntisymmetric (spinLift hn w) := by
  classical
  intro τ σ
  apply ae_of_all
  intro x
  unfold spinLift
  by_cases h : ∃ π : Equiv.Perm (Fin n), σ = distinctSpins hn ∘ π
  · have h' : ∃ π : Equiv.Perm (Fin n), σ ∘ τ = distinctSpins hn ∘ π := by
      refine ⟨h.choose*τ,?_⟩
      exact congrArg (fun σ : Spins n => σ ∘ τ) h.choose_spec
    rw [dif_pos h,dif_pos h']
    have hp : h'.choose = h.choose*τ := by
      apply Equiv.ext
      intro i
      apply distinctSpins_injective hn
      have h1 := congrFun h'.choose_spec i
      have h2 := congrFun h.choose_spec (τ i)
      exact h1.symm.trans h2
    rw [hp, mul_inv_rev, permute_comp, ← mul_assoc,mul_inv_cancel,one_mul,Equiv.Perm.sign_mul]
    simp only [Units.val_mul,Int.cast_mul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_intCast]
    ring
  · have h' : ¬ ∃ π : Equiv.Perm (Fin n), σ ∘ τ = distinctSpins hn ∘ π := by
      rintro ⟨π,hπ⟩
      apply h
      refine ⟨π*τ⁻¹,?_⟩
      funext i
      have hh := congrFun hπ (τ⁻¹ i)
      simpa using hh
    rw [dif_neg h,dif_neg h',mul_zero]

theorem spinLift_localized {mol : Molecule} {n : ℕ} {L : ℝ} (hn : n ≤ 2)
    {w : Config n → ℂ} (hw : IsLocalizedSolution mol L w) (hNZ : ¬ w =ᵐ[volume] 0) :
    IsLocalizedEigenvector mol L (spinLift hn w) := by
  classical
  refine ⟨⟨distinctSpins hn,by rw [spinLift_selected]; exact hNZ⟩,
    spinLift_antisymmetric hn w,fun σ => ?_⟩
  by_cases h : ∃ π : Equiv.Perm (Fin n), σ = distinctSpins hn ∘ π
  · have he : spinLift hn w σ = fun x =>
      ((Equiv.Perm.sign h.choose : ℤ) : ℝ) • w (permute h.choose⁻¹ x) := by
      funext x; simp [spinLift,h]
    rw [he]
    exact (hw.permuted h.choose⁻¹).const_smul _
  · have he : spinLift hn w σ = 0 := by funext x; simp [spinLift,h]
    rw [he]
    exact IsLocalizedSolution.zero mol n L

end MolecularGround
