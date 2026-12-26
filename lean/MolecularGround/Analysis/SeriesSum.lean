module

public import MolecularGround.Analysis.RayEquation
public import MolecularGround.Analysis.PointSolution

/-!
# The sum of the terms of a formal solution

The terms of a formal solution are `λ⁻ⁱ εⁱ gᵢ(ξ)` in the coordinates of the rays. Their sums solve
the equation of the tags up to high powers of `ε`.
-/

open MvPowerSeries

@[expose] public noncomputable section

namespace MolecularGround

namespace Rays

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Rays ι)

/-! ### One term -/

theorem radialDer_pderiv (a : ι) (g : MvPowerSeries ι PhaseRing) :
    R.radialDer (pderiv a g) = pderiv a (R.radialDer g) - pderiv a g := by
  have h : pderiv a (R.radialDer g) = pderiv a g + R.radialDer (pderiv a g) := by
    simp only [radialDer, radialDeriv_apply, map_sub, map_sum, Derivation.leibniz, smul_eq_mul,
      pderiv_inclusion, R.pderiv_V, apply_ite inclusion, map_one, map_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      fun b => pderiv_comm a b g, pderiv_mapCoeff]
    ring
  rw [h, add_sub_cancel_left]

theorem radialDer_phaseDeriv {c : ℂ} {g : MvPowerSeries ι PhaseRing}
    (hg : R.radialDer g = -c • g) (a : ι) :
    R.radialDer (phaseDeriv R.κ a g) = -(c + 1) • phaseDeriv R.κ a g := by
  have h1 : R.radialDer (C (PhaseRing.lam 1)) = 0 := by
    simp only [radialDer, radialDeriv_apply, mapCoeff_lam, pderiv_C, mul_zero,
      Finset.sum_const_zero, sub_zero]
  have h2 : R.radialDer (inclusion (pderiv a R.κ)) = -inclusion (pderiv a R.κ) := by
    rw [radialDer_inclusion, euler_pderiv, (R.euler_apply _).trans R.radial_κ, map_zero, zero_sub,
      map_neg]
  have h3 : ∀ (c : ℂ) (f : MvPowerSeries ι PhaseRing), c • f = inclusion (C c) * f := fun c f =>
    (inclusion_C_mul c f).symm
  rw [phaseDeriv, map_add, radialDer_pderiv, hg, Derivation.leibniz, Derivation.leibniz, h1, h2, hg]
  simp only [smul_eq_mul, neg_add, h3, map_add, map_neg, map_one, map_zero, Derivation.leibniz,
    pderiv_C, pderiv_inclusion]
  ring

theorem pull_lam (n : ℤ) : R.pull (C (PhaseRing.lam n)) = lamC n := substHom_C _

theorem phaseTwist_pull {γ : ℂ} {i : ℕ} {g : MvPowerSeries ι PhaseRing}
    (hg : R.radialDer g = -(γ + i) • g) (a : ι) :
    R.phaseTwist γ a (inclusion ε ^ i * R.pull g) =
      inclusion ε ^ (i + 1) * R.pull (phaseDeriv R.κ a g) := by
  rw [phaseTwist, twist_pull R hg, phaseDeriv, map_add R.pull, map_mul R.pull, map_mul R.pull,
    pull_lam]
  ring

theorem phaseTwist_lamC_mul (γ : ℂ) (n : ℤ) (a : ι) (F : MvPowerSeries (Option ι) PhaseRing) :
    R.phaseTwist γ a (lamC n * F) = lamC n * R.phaseTwist γ a F := by
  rw [phaseTwist, phaseTwist, twist_mul, grad_lamC]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem lamC_neg_add (i p : ℕ) : (lamC (-((i + p : ℕ) : ℤ)) : MvPowerSeries (Option ι) PhaseRing) =
    lamC (-p) * lamC (-i) := by
  rw [lamC_mul]
  congr 1
  push_cast
  ring

/-- The multipole of the order `p` in the coordinates of the rays. -/
def rayMultipole (H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)) (p : ℕ) :
    MvPolynomial (Fin 3) (MvPowerSeries (Option ι) ℂ) :=
  MvPolynomial.C (ε ^ p) * (H (p - 1)).map (substHom R.ξ)

/-- The part of the operator of the tags with the power `λ⁻ᵖ`. -/
def orderPart (γ : ℂ) (H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)) (p : ℕ)
    (F : Module.Dual ℂ expDecaying → MvPowerSeries (Option ι) PhaseRing)
    (ψ : Module.Dual ℂ expDecaying) : MvPowerSeries (Option ι) PhaseRing :=
  lamC (-p) * polyAct mulMap ((R.rayMultipole H p).map (inclusion : _ →ₐ[ℂ] _).toRingHom) F ψ +
    (if p = 1 then R.kineticFirst γ (F ψ) else 0) - if p = 2 then R.kineticSecond γ (F ψ) else 0

/-- The term of the order `i`. -/
def term (g : ℕ → Module.Dual ℂ expDecaying →ₗ[ℂ] MvPowerSeries ι PhaseRing) (i : ℕ)
    (ψ : Module.Dual ℂ expDecaying) : MvPowerSeries (Option ι) PhaseRing :=
  lamC (-i) * (inclusion ε ^ i * R.pull (g i ψ))

theorem pull_inclusion (f : MvPowerSeries ι ℂ) :
    R.pull (inclusion f) = inclusion (substHom R.ξ f) :=
  (map_substHom (algebraMap ℂ PhaseRing) R.ξ f).symm

variable {R}

theorem orderPart_term {γ : ℂ} {H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)}
    {g : ℕ → Module.Dual ℂ expDecaying →ₗ[ℂ] MvPowerSeries ι PhaseRing} {i : ℕ}
    (hg : ∀ ψ, R.radialDer (g i ψ) = -(γ + i) • g i ψ) (p : ℕ) (ψ : Module.Dual ℂ expDecaying) :
    R.orderPart γ H p (R.term g i) ψ = lamC (-((i + p : ℕ) : ℤ)) * (inclusion ε ^ (i + p) *
      R.pull (tagOp mulMap (fun h => (H h).map (inclusion (ι := ι) : _ →+* _)) (phaseDeriv R.κ)
        (inclusion (C R.rate * R.r⁻¹)) (fun a => inclusion (R.V a)) p (g i) ψ)) := by
  have h1 : ∀ a, R.phaseTwist γ a (R.term g i ψ) =
      lamC (-i) * (inclusion ε ^ (i + 1) * R.pull (phaseDeriv R.κ a (g i ψ))) := fun a => by
    rw [term, phaseTwist_lamC_mul, phaseTwist_pull R (hg ψ)]
  have h2 : ∀ a, R.phaseTwist γ a (R.phaseTwist γ a (R.term g i ψ)) = lamC (-i) *
      (inclusion ε ^ (i + 2) * R.pull (phaseDeriv R.κ a (phaseDeriv R.κ a (g i ψ)))) := fun a => by
    rw [h1, phaseTwist_lamC_mul, phaseTwist_pull R (γ := γ) (i := i + 1)]
    rw [radialDer_phaseDeriv R (hg ψ)]
    push_cast
    rw [add_assoc]
  have h3 : polyAct mulMap ((R.rayMultipole H p).map (inclusion : _ →ₐ[ℂ] _).toRingHom)
      (R.term g i) ψ = lamC (-i) * (inclusion ε ^ (i + p) * R.pull (polyAct mulMap
        ((H (p - 1)).map (inclusion (ι := ι) : _ →+* _)) (g i) ψ)) := by
    have h4 := map_polyAct (B := mulMap) (f := (AddMonoidHom.mulLeft
      (lamC (-i) * inclusion ε ^ i)).comp R.pull.toAddMonoidHom) (g := R.pull) (fun a b => by
        change lamC (-i) * inclusion ε ^ i * R.pull (a * b) =
          R.pull a * (lamC (-i) * inclusion ε ^ i * R.pull b)
        rw [map_mul]; ring) ((H (p - 1)).map (inclusion (ι := ι) : _ →+* _)) (g i) ψ
    have h5 : ((H (p - 1)).map (inclusion (ι := ι) : _ →+* _)).map R.pull =
        ((H (p - 1)).map (substHom R.ξ)).map (inclusion (ι := Option ι) : _ →+* _) := by
      rw [MvPolynomial.map_map, MvPolynomial.map_map]
      exact congrArg (fun f => MvPolynomial.map f _) (RingHom.ext R.pull_inclusion)
    have h6 : (R.rayMultipole H p).map (inclusion : _ →ₐ[ℂ] _).toRingHom = MvPolynomial.C
        (inclusion ε ^ p) *
          ((H (p - 1)).map (substHom R.ξ)).map (inclusion (ι := Option ι) : _ →+* _) := by
      rw [rayMultipole, map_mul, MvPolynomial.map_C]
      exact congrArg (fun f => MvPolynomial.C f * _) (map_pow inclusion ε p)
    rw [h6, polyAct_C_mul, ← h5, pow_add]
    refine (congrArg (inclusion ε ^ p * ·) (Eq.trans ?_ h4.symm)).trans ?_
    · exact congrArg (fun F => polyAct mulMap _ F ψ) (funext fun ψ => (mul_assoc _ _ _).symm)
    · change inclusion ε ^ p * (lamC (-i) * inclusion ε ^ i * R.pull _) = _
      ring
  have h4 : R.kineticFirst γ (R.term g i ψ) = lamC (-1) * lamC (-i) * (inclusion ε ^ (i + 1) *
      R.pull (inclusion (C R.rate * R.r⁻¹) * (∑ a, inclusion (R.V a) * phaseDeriv R.κ a (g i ψ) +
        algebraMap ℂ _ (((Fintype.card ι : ℂ) - 1) / 2) * g i ψ))) := by
    simp only [kineticFirst, h1]
    simp only [unit, ← Algebra.smul_def, ← inclusion_C_mul, map_mul, map_add, map_sum, pull_C, term,
      mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · ring
  have h5 : R.kineticSecond γ (R.term g i ψ) = lamC (-2) * lamC (-i) * (inclusion ε ^ (i + 2) *
      R.pull (algebraMap ℂ _ (1 / 2) *
        ∑ a, phaseDeriv R.κ a (phaseDeriv R.κ a (g i ψ)))) := by
    simp only [kineticSecond, h2, ← Algebra.smul_def, ← inclusion_C_mul, map_mul, map_sum, pull_C,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [orderPart, h3, h4, h5, tagOp, lamC_neg_add, map_sub R.pull, map_add R.pull]
  rcases eq_or_ne p 1 with rfl | hp
  · simp only [ite_true, OfNat.one_ne_ofNat, ite_false, map_zero, Nat.cast_one]
    ring
  · rcases eq_or_ne p 2 with rfl | hp'
    · simp only [ite_true, OfNat.ofNat_ne_one, ite_false, map_zero, Nat.cast_ofNat]
      ring
    · simp only [hp, hp', ite_false, map_zero]
      ring

/-! ### Sums of terms -/

variable (R) in
/-- The sum of the terms up to the order `M`. -/
def partialSum (g : ℕ → Module.Dual ℂ expDecaying →ₗ[ℂ] MvPowerSeries ι PhaseRing) (M : ℕ)
    (ψ : Module.Dual ℂ expDecaying) : MvPowerSeries (Option ι) PhaseRing :=
  ∑ i ∈ Finset.range (M + 1), R.term g i ψ

variable (R) in
theorem phaseTwist_sum (γ : ℂ) (a : ι) {α : Type*} (s : Finset α)
    (F : α → MvPowerSeries (Option ι) PhaseRing) :
    R.phaseTwist γ a (∑ i ∈ s, F i) = ∑ i ∈ s, R.phaseTwist γ a (F i) := by
  simp only [phaseTwist, twist, map_sum, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

variable (R) in
theorem orderPart_sum (γ : ℂ) (H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)) (p : ℕ)
    {α : Type*} (s : Finset α)
    (F : α → Module.Dual ℂ expDecaying → MvPowerSeries (Option ι) PhaseRing)
    (ψ : Module.Dual ℂ expDecaying) : R.orderPart γ H p (fun ψ => ∑ i ∈ s, F i ψ) ψ =
      ∑ i ∈ s, R.orderPart γ H p (F i) ψ := by
  have h1 : R.kineticFirst γ (∑ i ∈ s, F i ψ) = ∑ i ∈ s, R.kineticFirst γ (F i ψ) := by
    simp only [kineticFirst, phaseTwist_sum, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  have h2 : R.kineticSecond γ (∑ i ∈ s, F i ψ) = ∑ i ∈ s, R.kineticSecond γ (F i ψ) := by
    simp only [kineticSecond, phaseTwist_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [orderPart, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, polyAct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 2 <;> split_ifs <;> simp only [Finset.sum_const_zero]

variable {P S : expDecaying →ₗ[ℂ] expDecaying} {H : ℕ → MvPolynomial (Fin 3) (MvPowerSeries ι ℂ)}
  {γ : ℂ} {A : expDecaying} {g : ℕ → Module.Dual ℂ expDecaying →ₗ[ℂ] MvPowerSeries ι PhaseRing}

/-- The sum of the terms solves the equation up to high powers of `ε`. -/
theorem partialSum_equation (h : IsPointSolution P S H (C R.rate * R.r⁻¹) R.V R.κ γ A g)
    {M N : ℕ} (hN : M ≤ N) (ψ : Module.Dual ℂ expDecaying) :
    inclusion ε ^ (M + 1) ∣ R.partialSum g M ψ - R.partialSum g M (ψ ∘ₗ P) +
      ∑ p ∈ Finset.Icc 1 N, R.orderPart γ H p (R.partialSum g M) (ψ ∘ₗ (P + S)) := by
  have h1 : ∀ J, R.term g J ψ - R.term g J (ψ ∘ₗ P) + ∑ i ∈ Finset.range J,
      R.orderPart γ H (J - i) (R.term g i) (ψ ∘ₗ (P + S)) = 0 := fun J => by
    have h2 := congrArg (fun f => lamC (-J) * (inclusion ε ^ J * R.pull f)) (h.equation J ψ)
    simp only [map_add, map_sub, map_sum, map_zero, mul_add, mul_sub, mul_zero, Finset.mul_sum]
      at h2
    refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun i hi => ?_)) h2
    rw [orderPart_term (h.radial i), Nat.add_sub_cancel' (Finset.mem_range.1 hi).le]
  have h2 : R.partialSum g M ψ - R.partialSum g M (ψ ∘ₗ P) = -∑ i ∈ Finset.range (M + 1),
      ∑ J ∈ Finset.Ico (i + 1) (M + 1), R.orderPart γ H (J - i) (R.term g i) (ψ ∘ₗ (P + S)) := by
    have h3 := Finset.sum_congr rfl fun J (_ : J ∈ Finset.range (M + 1)) => h1 J
    rw [Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h3
    refine (eq_neg_of_add_eq_zero_left h3).trans (congrArg _ (Finset.sum_comm' fun J i => ?_))
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  have h3 : ∀ i, ∑ J ∈ Finset.Ico (i + 1) (M + 1), R.orderPart γ H (J - i) (R.term g i)
      (ψ ∘ₗ (P + S)) = ∑ p ∈ Finset.Ico 1 (M + 1 - i), R.orderPart γ H p (R.term g i)
        (ψ ∘ₗ (P + S)) := fun i =>
    Finset.sum_nbij (fun J => J - i) (fun J hJ => by simp only [Finset.mem_Ico] at hJ ⊢; omega)
      (fun J hJ J' hJ' hJJ => by simp only [Finset.coe_Ico, Set.mem_Ico] at hJ hJ' hJJ; omega)
      (fun p hp => ⟨p + i, by simp only [Finset.coe_Ico, Set.mem_Ico] at hp ⊢; omega, by simp⟩)
      fun _ _ => rfl
  have h4 : ∀ p, R.orderPart γ H p (R.partialSum g M) (ψ ∘ₗ (P + S)) = _ := fun p =>
    R.orderPart_sum γ H p (Finset.range (M + 1)) (R.term g) (ψ ∘ₗ (P + S))
  rw [h2, neg_add_eq_sub, Finset.sum_congr rfl fun p _ => h4 p, Finset.sum_comm,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [h3, ← Finset.sum_sdiff (s₁ := Finset.Ico 1 (M + 1 - i)) (s₂ := Finset.Icc 1 N) (fun p hp => by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hp ⊢; omega), add_sub_cancel_right]
  refine Finset.dvd_sum fun p hp => ?_
  simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Icc] at hp
  rw [orderPart_term (h.radial i)]
  exact ((pow_dvd_pow _ (by omega)).mul_right _).mul_left _

/-- The product of the sum with `E` solves the equation without the phase `κ`. -/
theorem exp_mul_partialSum_equation
    (h : IsPointSolution P S H (C R.rate * R.r⁻¹) R.V R.κ γ A g)
    {E : MvPowerSeries (Option ι) PhaseRing} (hE : R.rayEuler E = 0)
    (hE' : ∀ a, R.grad a E = lamC 1 *
      (inclusion (constHom (R.ϑ a)) - inclusion (C R.rate) * R.pull (inclusion (R.unit a)) +
        inclusion ε * R.pull (inclusion (pderiv a R.κ))) * E) {M N : ℕ} (hN : M ≤ N) (hN' : 2 ≤ N)
    (ψ : Module.Dual ℂ expDecaying) :
    inclusion ε ^ (M + 1) ∣ E * R.partialSum g M ψ - E * R.partialSum g M (ψ ∘ₗ P) +
      (R.rayKinetic γ (E * R.partialSum g M (ψ ∘ₗ (P + S))) + ∑ p ∈ Finset.Icc 1 N, lamC (-p) *
        polyAct mulMap ((R.rayMultipole H p).map (inclusion : _ →ₐ[ℂ] _).toRingHom)
          (fun ψ => E * R.partialSum g M ψ) (ψ ∘ₗ (P + S))) := by
  have h1 : ∀ ψ, R.rayEuler (R.partialSum g M ψ) = 0 := fun ψ => by
    simp only [partialSum, term, map_sum, Derivation.leibniz, Derivation.leibniz_pow, rayEuler_lamC,
      rayEuler_ε, rayEuler_pull, smul_zero, add_zero, Finset.sum_const_zero]
  have h2 : ∀ p : MvPolynomial (Fin 3) (MvPowerSeries (Option ι) PhaseRing), ∀ ψ,
      E * polyAct mulMap p (R.partialSum g M) ψ =
        polyAct mulMap p (fun ψ => E * R.partialSum g M ψ) ψ := fun p ψ => by
    have h3 := map_polyAct (B := mulMap) (f := AddMonoidHom.mulLeft E) (g := RingHom.id _)
      (fun a b => mul_left_comm E a b) p (R.partialSum g M) ψ
    rwa [MvPolynomial.map_id] at h3
  refine ((partialSum_equation h hN ψ).mul_left E).trans (dvd_of_eq ?_)
  rw [← exp_mul_kinetic R hE hE' (h1 _)]
  simp only [orderPart, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_Icc, le_refl, hN', (by omega : 1 ≤ N), (by omega : 1 ≤ 2), and_self, ite_true,
    ← h2, mul_left_comm (lamC _) E, ← Finset.mul_sum]
  ring

end Rays

end MolecularGround
