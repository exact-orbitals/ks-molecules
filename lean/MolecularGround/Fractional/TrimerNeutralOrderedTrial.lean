module

public import MolecularGround.Fractional.TrimerTaggedTrial

/-! The mirror-even spin trial in the ordered assignment convention. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ContDiff

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer.AtomicTrial

/-- The unnormalized even spin coefficient indexed by site spins. -/
def evenSiteSign (σ : Spins 3) : ℤ :=
  if σ = ![0,1,0] then 1 else if σ = ![0,0,1] then -1 else 0

/-- The permutation from ordered electron slots to occupied sites. -/
def orderedAssignment (a : Fin 3 × Bool) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (siteOrder a) (siteOrder_bijective a)

/-- The Boolean sign cancels the explicit reversed-order sign in the
localized spinor. -/
def evenAssignmentSign (a : Fin 3 × Bool) (σ : Spins 3) : ℤ :=
  (if a.2 then -1 else 1) * (Equiv.Perm.sign (orderedAssignment a) : ℤ) *
    evenSiteSign (σ ∘ (orderedAssignment a).symm)

/-- Unit spin amplitude for each of the six localized products. -/
def evenAssignmentAmplitude (a : Fin 3 × Bool) : SpinAmplitude :=
  WithLp.toLp 2 fun σ => ((evenAssignmentSign a σ : ℤ) : ℂ) / (Real.sqrt 2 : ℝ)

private theorem evenAssignmentSign_sq (a : Fin 3 × Bool) :
    ∑ σ, evenAssignmentSign a σ ^ 2 = 2 := by
  have h0 : (∑ σ : Spins 3, evenSiteSign σ ^ 2) = 2 := by decide +kernel
  have he :=
    (Equiv.arrowCongr (orderedAssignment a) (Equiv.refl (Fin 2))).sum_comp
      (fun σ : Spins 3 => evenSiteSign σ ^ 2)
  have h' : (∑ σ : Spins 3, evenSiteSign (σ ∘ (orderedAssignment a).symm) ^ 2) = 2 := by
    exact he.trans h0
  unfold evenAssignmentSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign (orderedAssignment a)) with hp|hp <;>
    cases h : a.2 <;> simpa [hp,h,neg_pow] using h'

/-- Physical spin amplitudes, with the units of the tagged trial. -/
theorem evenAssignmentAmplitude_norm (a : Fin 3 × Bool) :
    ‖evenAssignmentAmplitude a‖ = 1 := by
  have h : ‖evenAssignmentAmplitude a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hhalf (σ : Spins 3) :
        ‖evenAssignmentAmplitude a σ‖ ^ 2 = (evenAssignmentSign a σ : ℝ) ^ 2 / 2 := by
      change ‖((evenAssignmentSign a σ : ℤ) : ℂ) / (Real.sqrt 2 : ℝ)‖ ^ 2 = _
      rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt (by norm_num), sq_abs]
    simp_rw [hhalf]
    rw [← Finset.sum_div]
    have hh : (∑ σ : Spins 3, (evenAssignmentSign a σ : ℝ) ^ 2) = 2 := by
      exact_mod_cast evenAssignmentSign_sq a
    rw [hh]
    norm_num
  nlinarith [norm_nonneg (evenAssignmentAmplitude a)]


theorem assignment_inj : Function.Injective orderedAssignment := by
  have h : ∀ a b : Fin 3 × Bool, (∀ i, siteOrder a i = siteOrder b i) → a = b := by
    decide +kernel
  exact fun a b hab => h a b (fun i => congrArg (fun p : Equiv.Perm (Fin 3) => p i) hab)

theorem assignment_surj : Function.Surjective orderedAssignment := by
  have h : ∀ p : Equiv.Perm (Fin 3), ∃ a : Fin 3 × Bool, ∀ i, siteOrder a i = p i := by
    decide +kernel
  intro p
  obtain ⟨a,ha⟩ := h p
  exact ⟨a,Equiv.ext ha⟩

/-- All six ordered assignments with no repetitions. -/
def assignmentEquiv : (Fin 3 × Bool) ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective orderedAssignment ⟨assignment_inj,assignment_surj⟩

/-- The canonical even trial, in the exact localized tagged normalization. -/
def evenOrderedTrial {D R K : ℝ} (g : EquilateralTrimer D) (T : AtomicTrial R K)
    (x : Config 3) : SpinAmplitude :=
  T.localizedSpinor g evenAssignmentAmplitude x

private theorem ordered_product_coefficient {D R K : ℝ}
    (g : EquilateralTrimer D) (T : AtomicTrial R K) (a : Fin 3 × Bool)
    (σ : Spins 3) (x : Config 3) :
    ((if a.2 then (-1 : ℂ) else 1) •
      (T.product g (siteOrder a) x • evenAssignmentAmplitude a)) σ =
      (T.product g (assignmentEquiv a) x *
        ((Equiv.Perm.sign (assignmentEquiv a) : ℤ) : ℂ) *
        (evenSiteSign (σ ∘ (assignmentEquiv a).symm) : ℂ)) / (Real.sqrt 2 : ℝ) := by
  have ha : assignmentEquiv a = orderedAssignment a := rfl
  have hs : (assignmentEquiv a : Fin 3 → Fin 3) = siteOrder a := rfl
  rw [hs,ha]
  change (if a.2 then (-1 : ℂ) else 1) *
    (T.product g (siteOrder a) x * (((evenAssignmentSign a σ : ℤ) : ℂ) / (Real.sqrt 2 : ℝ))) = _
  unfold evenAssignmentSign
  push_cast
  cases a.2 <;> push_cast <;> simp <;> ring

/-- Exact coefficient identity relating the two grouped spectator orders to
the signed permutation expansion. -/
theorem evenOrderedTrial_expansion {D R K : ℝ}
    (g : EquilateralTrimer D) (T : AtomicTrial R K) (σ : Spins 3) (x : Config 3) :
    evenOrderedTrial g T x σ = ((1 / Real.sqrt 6 : ℝ) : ℂ) *
      ∑ p : Equiv.Perm (Fin 3), (T.product g p x * ((Equiv.Perm.sign p : ℤ) : ℂ) *
        (evenSiteSign (σ ∘ p.symm) : ℂ)) / (Real.sqrt 2 : ℝ) := by
  unfold evenOrderedTrial localizedSpinor
  rw [show (1 / Real.sqrt 6 : ℝ) •
      (∑ i : Fin 3, (T.product g (siteOrder (i,false)) x • evenAssignmentAmplitude (i,false) -
        T.product g (siteOrder (i,true)) x • evenAssignmentAmplitude (i,true))) =
      (((1 / Real.sqrt 6 : ℝ) : ℂ) •
      (∑ i : Fin 3, (T.product g (siteOrder (i,false)) x • evenAssignmentAmplitude (i,false) -
        T.product g (siteOrder (i,true)) x • evenAssignmentAmplitude (i,true)))) by rfl]
  change ((1 / Real.sqrt 6 : ℝ) : ℂ) * _ = _
  apply congrArg (((1 / Real.sqrt 6 : ℝ) : ℂ) * ·)
  rw [← assignmentEquiv.sum_comp, Fintype.sum_prod_type]
  let L := EuclideanSpace.proj (𝕜 := ℂ) σ
  change L (∑ i : Fin 3, (T.product g (siteOrder (i,false)) x • evenAssignmentAmplitude (i,false) -
    T.product g (siteOrder (i,true)) x • evenAssignmentAmplitude (i,true))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (T.product g (siteOrder (i,false)) x • evenAssignmentAmplitude (i,false) -
        T.product g (siteOrder (i,true)) x • evenAssignmentAmplitude (i,true)) σ = _
  rw [Fintype.sum_bool, ← ordered_product_coefficient, ← ordered_product_coefficient]
  simp [sub_eq_add_neg, add_comm]

end MolecularGround.Fractional.Trimer.AtomicTrial
