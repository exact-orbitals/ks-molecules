module

public import MolecularGround.Analysis.SoftForm
public import MolecularGround.Analysis.Threshold

/-!
# Exponential tails

Let `E` be a lower bound of the energy of `n + 1` electrons and `E' > E` one of the energy of `n`
electrons. Then the weights `exp (r L t / (L + t))`, where `t` is about the distance of one
electron, are bounded in `L²` by the norm and the energy above `E`
(`exists_tail_bound`). The factor of the norm does not depend on `L`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ}

/-- A smooth function that completes a small family to a partition with `∑ aₖ² = 1`. -/
lemma isBoundedSmooth_remainder {κ : Type*} [Fintype κ] {f : κ → Config n → ℝ}
    (hf : ∀ k, IsBoundedSmooth (f k)) (h : ∀ x, ∑ k, f k x ^ 2 ≤ 1 / 2) :
    IsBoundedSmooth (fun x => √(1 - ∑ k, f k x ^ 2)) ∧ ∀ q x,
      partialDeriv q (fun x => √(1 - ∑ k, f k x ^ 2)) x ^ 2 ≤ ∑ k, partialDeriv q (f k) x ^ 2 := by
  set a : Config n → ℝ := fun x => √(1 - ∑ k, f k x ^ 2) with ha
  have h1 : ContDiff ℝ ∞ a := (contDiff_const.sub (ContDiff.sum fun k _ =>
    (hf k).smooth.pow 2)).sqrt fun x => by linarith [h x]
  have h2 : ∀ x, a x * a x = 1 - ∑ k, f k x * f k x := fun x => by
    simp only [← sq]
    exact Real.sq_sqrt (by linarith [h x])
  have hd := fun k x => ((hf k).smooth.differentiable (by simp)) x
  have hda := h1.differentiable (by simp)
  have h3 : ∀ q x, partialDeriv q a x ^ 2 ≤ ∑ k, partialDeriv q (f k) x ^ 2 := by
    intro q x
    have h4 : partialDeriv q (fun x => a x * a x + ∑ k, f k x * f k x) x = 0 := by
      simp only [h2, sub_add_cancel]
      simp [partialDeriv]
    have h5 : _ = partialDeriv q (fun x => a x * a x) x +
        partialDeriv q (fun x => ∑ k, f k x * f k x) x :=
      partialDeriv_add ((hda x).mul (hda x)) (DifferentiableAt.fun_sum
        (u := Finset.univ) fun k _ => (hd k x).mul (hd k x)) q
    have h6 := partialDeriv_sum (s := Finset.univ) (f := fun k x => f k x * f k x) (x := x)
      (fun k _ => (hd k x).mul (hd k x)) q
    simp only [partialDeriv_mul (hd _ x) (hd _ x)] at h6
    have h7 : ∑ k, (f k x * partialDeriv q (f k) x + partialDeriv q (f k) x * f k x) =
        2 * ∑ k, f k x * partialDeriv q (f k) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h8 : a x * partialDeriv q a x = -∑ k, f k x * partialDeriv q (f k) x := by
      have h9 := partialDeriv_mul (hda x) (hda x) (i := q)
      have h10 := h4.symm.trans h5
      rw [h6, h7, h9] at h10
      linarith
    have h9 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => f k x)
      fun k => partialDeriv q (f k) x
    have h10 : a x ^ 2 = 1 - ∑ k, f k x ^ 2 := by simpa only [sq] using h2 x
    have h11 : a x ^ 2 * partialDeriv q a x ^ 2 = (∑ k, f k x * partialDeriv q (f k) x) ^ 2 := by
      rw [← mul_pow, h8, neg_sq]
    have h12 : 0 ≤ ∑ k, partialDeriv q (f k) x ^ 2 := by positivity
    nlinarith [h x, sq_nonneg (partialDeriv q a x)]
  refine ⟨⟨h1, ⟨1, fun x => ?_⟩, ?_⟩, h3⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (by linarith [show 0 ≤ ∑ k, f k x ^ 2 by positivity])
  · choose C hC using fun k => (hf k).bounded_deriv
    refine ⟨1 + ∑ k, C k ^ 2, fun q x => ?_⟩
    have h4 : ∑ k, partialDeriv q (f k) x ^ 2 ≤ ∑ k, C k ^ 2 :=
      Finset.sum_le_sum fun k _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC k q x) 2
    nlinarith [h3 q x, sq_abs (partialDeriv q a x), sq_nonneg (|partialDeriv q a x| - 1)]

/-- The weight `exp (r L t / (L + t))`, where `t = √(1 + |xⱼ|²)`. -/
def tailWeight (r L : ℝ) (j : Fin n) (x : Config n) : ℝ :=
  Real.exp (r * (L * powerAt j (1 / 2) x / (L + powerAt j (1 / 2) x)))

section TailWeight

variable {r L : ℝ} (hr : 0 ≤ r) (hL : 0 < L) (j : Fin n)
include hr hL

lemma tailWeight_le (x : Config n) : tailWeight r L j x ≤ Real.exp (r * L) := by
  have h1 := powerAt_pos j (1 / 2) x
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hr)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma tailWeight_le_exp (x : Config n) : tailWeight r L j x ≤ Real.exp (r * (1 + ‖pos x j‖)) := by
  have h1 := powerAt_pos j (1 / 2) x
  have h2 : powerAt j (1 / 2) x ≤ 1 + ‖pos x j‖ := by
    rw [powerAt, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (pos x j)]⟩
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_trans ?_ h2) hr)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

omit hr in
lemma contDiff_tailWeight : ContDiff ℝ ∞ (tailWeight r L j : Config n → ℝ) := by
  have h1 : ContDiff ℝ ∞ (powerAt j (1 / 2) : Config n → ℝ) := contDiff_powerAt j _
  exact (contDiff_const.mul ((contDiff_const.mul h1).div (contDiff_const.add h1) fun x =>
    (add_pos hL (powerAt_pos j _ x)).ne')).exp

omit hr in
lemma partialDeriv_tailWeight (q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (tailWeight r L j) x =
      tailWeight r L j x * (r * (L / (L + powerAt j (1 / 2) x)) ^ 2) * sat j q x := by
  have h1 := powerAt_pos j (1 / 2) x
  have h2 : HasDerivAt (fun t => Real.exp (r * (L * t / (L + t))))
      (tailWeight r L j x * (r * (L / (L + powerAt j (1 / 2) x)) ^ 2)) (powerAt j (1 / 2) x) := by
    have h3 := (((hasDerivAt_id (powerAt j (1 / 2) x)).const_mul L).div
      ((hasDerivAt_id (powerAt j (1 / 2) x)).const_add L) (add_pos hL h1).ne').const_mul r |>.exp
    refine h3.congr_deriv ?_
    simp only [id, tailWeight]
    congr 2
    field_simp
    ring
  have h3 := h2.comp_hasFDerivAt x
    (((contDiff_powerAt j (1 / 2)).differentiable (by simp)) x).hasFDerivAt
  rw [← partialDeriv_half, partialDeriv, partialDeriv]
  exact (congrArg (· (EuclideanSpace.single q 1)) h3.fderiv).trans rfl

omit hr in
lemma sq_partialDeriv_tailWeight_le (q : Fin n × Fin 3) (x : Config n) :
    partialDeriv q (tailWeight r L j) x ^ 2 ≤
      if q.1 = j then r ^ 2 * tailWeight r L j x ^ 2 else 0 := by
  have h1 := powerAt_pos j (1 / 2) x
  rw [partialDeriv_tailWeight hL]
  split_ifs with hq
  · have h2 : (L / (L + powerAt j (1 / 2) x)) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have h3 : 0 ≤ (L / (L + powerAt j (1 / 2) x)) ^ 2 := by positivity
    have h4 : ((L / (L + powerAt j (1 / 2) x)) ^ 2 * |sat j q x|) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity)
        ((mul_le_of_le_one_right h3 (abs_sat_le j q x)).trans h2)
    calc _ = r ^ 2 * tailWeight r L j x ^ 2 *
          ((L / (L + powerAt j (1 / 2) x)) ^ 2 * |sat j q x|) ^ 2 := by
          rw [mul_pow _ |sat j q x|, sq_abs]
          ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h4
  · rw [sat, coordAt, ite_eq_right hq]
    simp

lemma isBoundedSmooth_tailWeight (c : ℝ) :
    IsBoundedSmooth fun x : Config n => c * tailWeight r L j x := by
  have h0 := contDiff_tailWeight (r := r) hL j
  have h1 : ∀ x : Config n, 0 < tailWeight r L j x := fun x => Real.exp_pos _
  refine ⟨contDiff_const.mul h0, ⟨|c| * Real.exp (r * L), fun x => ?_⟩,
    ⟨|c| * (r * Real.exp (r * L)), fun q x => ?_⟩⟩
  · rw [abs_mul, abs_of_pos (h1 x)]
    exact mul_le_mul_of_nonneg_left (tailWeight_le hr hL j x) (abs_nonneg _)
  · rw [partialDeriv_const_mul h0, abs_mul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left
      (tailWeight_le hr hL j x) hr)) (abs_nonneg _)
    refine abs_le_of_sq_le_sq' ?_ (by have := h1 x; positivity) |> abs_le.2
    refine (sq_partialDeriv_tailWeight_le hL j q x).trans ?_
    split_ifs
    · rw [mul_pow]
    · positivity

end TailWeight

lemma tailWeight_permute (r L : ℝ) (j : Fin n) (π : Equiv.Perm (Fin n)) (x : Config n) :
    tailWeight r L j (permute π x) = tailWeight r L (π j) x := by
  simp only [tailWeight, powerAt, pos_permute]

/-- The part of the localization formula with the gradients of the weights. -/
lemma sum_integral_partialDeriv_le {u : Config n → ℂ} (hu : MemLp u 2 volume)
    {f : Fin n → Config n → ℝ} {a : Config n → ℝ} (ha : IsBoundedSmooth a)
    (hf : ∀ j, IsBoundedSmooth (f j)) {r : ℝ}
    (h1 : ∀ q x, partialDeriv q a x ^ 2 ≤ ∑ j, partialDeriv q (f j) x ^ 2)
    (h2 : ∀ j q x, partialDeriv q (f j) x ^ 2 ≤ if q.1 = j then r ^ 2 * f j x ^ 2 else 0) :
    (∑ q, ∫ x, ‖partialDeriv q a x • u x‖ ^ 2) + ∑ j, ∑ q, ∫ x, ‖partialDeriv q (f j) x • u x‖ ^ 2 ≤
      6 * r ^ 2 * ∑ j, ∫ x, ‖f j x • u x‖ ^ 2 := by
  have i1 := fun q => (ha.memLp_deriv hu q).integrable_norm_pow two_ne_zero
  have i2 := fun j q => ((hf j).memLp_deriv hu q).integrable_norm_pow two_ne_zero
  have i3 := fun j => ((hf j).memLp hu).integrable_norm_pow two_ne_zero
  have i4 := integrable_finsetSum Finset.univ fun q _ => i1 q
  have i5 := integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ
    fun q _ => i2 j q
  simp only [← integral_finsetSum _ fun q _ => i2 _ q]
  rw [← integral_finsetSum _ fun q _ => i1 q, ← integral_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun q _ => i2 j q, ← integral_finsetSum _ fun j _ => i3 j,
    ← integral_const_mul]
  rw [← integral_add i4 i5]
  refine integral_mono (i4.add i5)
    ((integrable_finsetSum _ fun j _ => i3 j).const_mul _) fun x => ?_
  have h3 : ∀ c : ℝ, ‖c • u x‖ ^ 2 = c ^ 2 * ‖u x‖ ^ 2 := fun c => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h4 : ∀ j, ∑ q, partialDeriv q (f j) x ^ 2 ≤ 3 * (r ^ 2 * f j x ^ 2) := fun j =>
    (Finset.sum_le_sum fun q _ => h2 j q x).trans_eq (by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp)
  have h5 : ∑ q, partialDeriv q a x ^ 2 ≤ ∑ j, ∑ q, partialDeriv q (f j) x ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun q _ => h1 q x
  have h6 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h4 j
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h6
  simp only [h3, ← Finset.sum_mul]
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **Exponential tails.** -/
theorem exists_tail_bound (mol : Molecule) {n : ℕ} {E E' : ℝ} (h : E < E')
    (hE : (E : EReal) ≤ groundEnergy mol (n + 1)) (hE' : (E' : EReal) ≤ groundEnergy mol n) :
    ∃ r > 0, ∃ C : ℝ, ∀ L > 0, ∃ K : ℝ, ∀ s : State mol (n + 1),
      ∑ j, ∑ σ, ∫ x, ‖tailWeight r L j x • s.ψ σ x‖ ^ 2 ≤ C * s.normSq + K * s.excess E := by
  set δ := E' - E with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨C, R, hC, hT⟩ := exists_threshold_bound mol (η := δ / 4) (by linarith) hE'
  set r := √(δ / 12)
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = δ / 12 := Real.sq_sqrt (by linarith)
  set B := Real.exp (r * (1 + |R|))
  refine ⟨r, hr, 2 / δ * (C * B ^ 2 * (n + 1)), fun L hL => ?_⟩
  -- the small factor of the weights
  set M : ℝ := 2 * (n + 1) * Real.exp (r * L) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  set c := √M⁻¹
  have hc : c ^ 2 = M⁻¹ := Real.sq_sqrt (by positivity)
  refine ⟨2 / δ * M, fun s => ?_⟩
  set f : Fin (n + 1) → Config (n + 1) → ℝ := fun j x => c * tailWeight r L j x with hf
  have hfb : ∀ j, IsBoundedSmooth (f j) := fun j => isBoundedSmooth_tailWeight hr.le hL j c
  have hf2 : ∀ x, ∑ j, f j x ^ 2 ≤ 1 / 2 := fun x => by
    have h1 : ∀ j, f j x ^ 2 ≤ M⁻¹ * Real.exp (r * L) ^ 2 := fun j => by
      rw [hf, mul_pow, hc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
        (tailWeight_le hr.le hL j x) 2) (by positivity)
    refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
    push_cast
    field_simp
  obtain ⟨ha, ha'⟩ := isBoundedSmooth_remainder hfb hf2
  set a : Config (n + 1) → ℝ := fun x => √(1 - ∑ k, f k x ^ 2) with ha0
  have hsym : ∀ (π : Equiv.Perm (Fin (n + 1))) x, a (permute π x) = a x := fun π x => by
    simp only [ha0, hf, tailWeight_permute]
    rw [Equiv.sum_comp π fun k => (c * tailWeight r L k x) ^ 2]
  let g : Option (Fin (n + 1)) → Config (n + 1) → ℝ := fun o => o.elim a f
  have hg : ∀ o, IsBoundedSmooth (g o) := by
    rintro (_ | j)
    exacts [ha, hfb j]
  have hg1 : ∀ x, ∑ o, g o x ^ 2 = 1 := fun x => by
    rw [Fintype.sum_option]
    change a x ^ 2 + ∑ j, f j x ^ 2 = 1
    rw [ha0, Real.sq_sqrt (by linarith [hf2 x]), sub_add_cancel]
  -- the norms and the energies of the products
  let N : Option (Fin (n + 1)) → ℝ := fun o => ∑ σ, ∫ x, ‖g o x • s.ψ σ x‖ ^ 2
  let A : Option (Fin (n + 1)) → ℝ := fun o =>
    ∑ σ, energyForm mol (fun x => g o x • s.ψ σ x) (mulGradient (g o) (s.ψ σ) (s.grad σ))
  have hN : N none + ∑ j, N (some j) = s.normSq := by
    rw [← Fintype.sum_option (f := N), Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_finsetSum _ fun o _ =>
      ((hg o).memLp (s.hasH1Gradient σ).memLp).integrable_norm_pow two_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul, hg1, one_mul]
  have hA : A none + ∑ j, A (some j) ≤ s.energy + 3 * r ^ 2 * ∑ j, N (some j) := by
    have h1 : ∑ j, N (some j) = ∑ σ, ∑ j, ∫ x, ‖f j x • s.ψ σ x‖ ^ 2 := Finset.sum_comm
    rw [← Fintype.sum_option (f := A), Finset.sum_comm, h1, Finset.mul_sum, State.energy_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [(s.hasH1Gradient σ).sum_energyForm_smul hg hg1, Fintype.sum_option]
    have h2 := sum_integral_partialDeriv_le (r := r) (s.hasH1Gradient σ).memLp ha hfb ha'
      fun j q x => by
        rw [hf, partialDeriv_const_mul (contDiff_tailWeight hL j), mul_pow, mul_pow]
        refine (mul_le_mul_of_nonneg_left (sq_partialDeriv_tailWeight_le hL j q x)
          (sq_nonneg c)).trans_eq ?_
        split_ifs <;> ring
    change _ + 1 / 2 * ((∑ q, ∫ x, ‖partialDeriv q a x • s.ψ σ x‖ ^ 2) +
      ∑ j, ∑ q, ∫ x, ‖partialDeriv q (f j) x • s.ψ σ x‖ ^ 2) ≤ _
    linarith
  have h0 : E * N none ≤ A none := by
    have h1 := (s.mul ha hsym).excess_nonneg hE
    exact sub_nonneg.1 h1
  have h1 : ∀ j, (E' - δ / 4) * N (some j) ≤ A (some j) + C * (c ^ 2 * B ^ 2 * s.normSq) := by
    intro j
    refine (hT s j (fun X => c * tailWeight r L 0 X)
      (contDiff_const.mul (contDiff_tailWeight hL 0)) (f j) (hfb j) fun x => ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC) _)
    · simp only [hf, tailWeight, powerAt, Division.pos_leaving, oneLeaves_inl]
    · rw [State.normSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
        ((s.hasH1Gradient σ).integrable_sq.const_mul _) (ae_of_all _ fun x => ?_)
      · dsimp only
        split_ifs <;> positivity
      · dsimp only
        split_ifs with hx
        · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hf, mul_pow]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Real.exp_pos _).le ((tailWeight_le_exp hr.le hL j x).trans (Real.exp_le_exp.2 ?_)) 2)
            (sq_nonneg c)) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self R]) hr.le
        · positivity
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  have h3 : ∑ j, N (some j) = c ^ 2 * ∑ j, ∑ σ, ∫ x, ‖tailWeight r L j x • s.ψ σ x‖ ^ 2 := by
    simp only [Finset.mul_sum, ← integral_const_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ =>
      integral_congr_ae (ae_of_all _ fun x => ?_)
    change ‖(c * tailWeight r L j x) • s.ψ σ x‖ ^ 2 = _
    rw [mul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  set T := ∑ j, ∑ σ, ∫ x, ‖tailWeight r L j x • s.ψ σ x‖ ^ 2
  have h4 : δ / 2 * ∑ j, N (some j) ≤
      s.excess E + (n + 1) * (C * (c ^ 2 * B ^ 2 * s.normSq)) := by
    rw [State.excess, ← hN]
    rw [hr2] at hA
    rw [show E' = E + δ by rw [hδ]; ring, ← hN] at h2
    linarith
  rw [h3, hc] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 / δ * M by positivity)
  have h6 : 2 / δ * M * (δ / 2 * (M⁻¹ * T)) = T := by field_simp
  rw [h6] at h5
  refine h5.trans_eq ?_
  field_simp
  ring

end MolecularGround
