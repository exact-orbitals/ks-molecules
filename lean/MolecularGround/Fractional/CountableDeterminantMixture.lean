module

public import MolecularGround.Fractional.DeterminantMarginalEncoding

/-!
# Systematic sampling of countably many spin orbitals

Translate all cumulative sums by the same uniform offset in (0,1). Each
unit jump of the rounded sums selects an orbital. The jumps stop after
finitely many indices, so the fibers over finite subsets form a countable
probability table.
-/

open MeasureTheory Filter Topology Finset

public section

namespace MolecularGround.Fractional

private lemma floor_average {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => (⌊a + t⌋₊ : ℝ)) (Set.Ioo 0 1) ∧
    (∫ t in Set.Ioo (0 : ℝ) 1, (⌊a + t⌋₊ : ℝ)) = a := by
  let c := (⌊a⌋₊ : ℝ) + 1 - a
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have hc : 0 < c := by unfold c; linarith
  have hc' : c ≤ 1 := by unfold c; linarith
  let f := (Set.Ici c).indicator (fun _ => (1 : ℝ))
  have he : (fun t : ℝ => (⌊a + t⌋₊ : ℝ)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun t => (⌊a⌋₊ : ℝ) + f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    by_cases h : c ≤ t
    · have hh : ⌊a + t⌋₊ = ⌊a⌋₊ + 1 := by
        rw [Nat.floor_eq_iff (by linarith : 0 ≤ a + t), Nat.cast_add, Nat.cast_one]
        unfold c at h
        constructor <;> linarith
      simp [f, Set.indicator_of_mem (Set.mem_Ici.mpr h), hh]
    · have hh : ⌊a + t⌋₊ = ⌊a⌋₊ := by
        rw [Nat.floor_eq_iff (by linarith : 0 ≤ a + t)]
        unfold c at h
        constructor <;> linarith
      simp [f, Set.indicator_of_notMem (show t ∉ Set.Ici c from h), hh]
  have hi : IntegrableOn (fun _ : ℝ => (⌊a⌋₊ : ℝ)) (Set.Ioo 0 1) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hf : IntegrableOn f (Set.Ioo 0 1) :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).indicator measurableSet_Ici
  refine ⟨(hi.add hf).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hi hf, setIntegral_const]
  unfold f
  have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Ici c = Set.Ico c 1 := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ico]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨hc.trans_le h, h'⟩, h⟩
  rw [setIntegral_indicator measurableSet_Ici, hset, setIntegral_const, Real.volume_real_Ioo,
    Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hc')]
  simp only [smul_eq_mul, sub_zero, max_eq_left zero_le_one, one_mul, mul_one, c]
  ring

private lemma jump_measure {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ a + 1) :
    volume.real (Set.Ioo (0 : ℝ) 1 ∩ {t | ⌊a + t⌋₊ < ⌊b + t⌋₊}) = b - a := by
  obtain ⟨ia, ea⟩ := floor_average ha
  obtain ⟨ib, eb⟩ := floor_average (ha.trans hab)
  have hm : MeasurableSet {t : ℝ | ⌊a + t⌋₊ < ⌊b + t⌋₊} :=
    measurableSet_lt (measurable_const.add measurable_id).nat_floor
      (measurable_const.add measurable_id).nat_floor
  have he : (fun t : ℝ => (⌊b + t⌋₊ : ℝ) - (⌊a + t⌋₊ : ℝ)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      {t : ℝ | ⌊a + t⌋₊ < ⌊b + t⌋₊}.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 := Nat.floor_mono (add_le_add_left hab t)
    have h2 : ⌊b + t⌋₊ ≤ ⌊a + t⌋₊ + 1 := by
      rw [← Nat.floor_add_one (add_nonneg ha ht.1.le)]
      exact Nat.floor_mono (by linarith)
    rw [Set.indicator]
    simp only [Set.mem_ofPred_eq]
    split
    · rw [show ⌊b + t⌋₊ = ⌊a + t⌋₊ + 1 by omega]
      push_cast
      ring
    · rw [show ⌊b + t⌋₊ = ⌊a + t⌋₊ by omega, sub_self]
  have h := integral_congr_ae he
  rw [integral_sub ib ia, eb, ea, setIntegral_indicator hm, setIntegral_const, smul_eq_mul,
    mul_one] at h
  exact h.symm

private lemma rounded_support {N : ℝ} {x : ℕ → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hs : HasSum x N)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let r := fun n => ⌊(∑ i ∈ range n, x i) + t⌋₊
    ∃ S : Finset ℕ, (∀ i, i ∈ S ↔ r i < r (i + 1)) ∧
      (S.card = ⌊N⌋₊ ∨ S.card = ⌈N⌉₊) := by
  intro r
  have hm : Monotone r := monotone_nat_of_le_succ fun n => by
    unfold r
    rw [sum_range_succ]
    exact Nat.floor_mono (by linarith [(hx n).1])
  have hn (n) : 0 ≤ (∑ i ∈ range n, x i) + t :=
    add_nonneg (sum_nonneg fun i _ => (hx i).1) ht.1.le
  have hu (n) : r n ≤ ⌈N⌉₊ := by
    apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (hn n), Nat.cast_succ]
    linarith [sum_le_hasSum (range n) (fun i _ => (hx i).1) hs, Nat.le_ceil N, ht.2]
  have hb : BddAbove (Set.range r) := ⟨⌈N⌉₊, by rintro _ ⟨n, rfl⟩; exact hu n⟩
  obtain ⟨k, hk⟩ := Nat.sSup_mem (Set.range_nonempty r) hb
  have hmax (n) : r n ≤ r k := by rw [hk]; exact le_csSup hb (Set.mem_range_self n)
  have hl : ⌊N⌋₊ ≤ r k := by
    have hlt : (⌊N⌋₊ : ℝ) < N + t :=
      (Nat.floor_le (hs.nonneg fun i => (hx i).1)).trans_lt (lt_add_of_pos_right N ht.1)
    obtain ⟨n, h⟩ := ((hs.tendsto_sum_nat.add_const t).eventually (lt_mem_nhds hlt)).exists
    exact (Nat.le_floor h.le).trans (hmax n)
  let S := fun n => (range n).filter fun i => r i < r (i+1)
  have hc : ∀ n, (S n).card = r n := by
    intro n
    induction n with
    | zero =>
      have h : ⌊t⌋₊ = 0 := (Nat.floor_eq_iff ht.1.le).mpr (by simpa using ⟨ht.1.le, ht.2⟩)
      simp [S, r, h]
    | succ n ih =>
      have hstep : r (n+1) ≤ r n + 1 := by
        unfold r
        rw [sum_range_succ, ← Nat.floor_add_one (hn n)]
        exact Nat.floor_mono (by linarith [(hx n).2])
      have hle : r n ≤ r (n+1) := hm (Nat.le_succ n)
      unfold S at *
      rw [card_filter, sum_range_succ, ← card_filter, ih]
      split <;> omega
  refine ⟨S k, fun i => ?_, ?_⟩
  · simp only [S, mem_filter, mem_range]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    exact lt_of_not_ge fun hi => (not_lt.mpr ((hmax _).trans (hm hi))) h
  · rw [hc]
    have := hu k
    have := Nat.ceil_le_floor_add_one N
    omega

private lemma sum_fibers {D : Finset ℕ → Set ℝ}
    (hd : Pairwise (Function.onFun Disjoint D)) (hm : ∀ S, MeasurableSet (D S))
    (P : Finset ℕ → Prop) [DecidablePred P] {U : Set ℝ}
    (hu : ∀ t, t ∈ U ↔ ∃ S, P S ∧ t ∈ D S) (hf : volume U ≠ ⊤) :
    HasSum (fun S => if P S then volume.real (D S) else 0) (volume.real U) := by
  let V := fun S => if P S then D S else ∅
  have he : U = ⋃ S, V S := by
    ext t
    simp only [hu, Set.mem_iUnion]
    apply exists_congr
    intro S
    by_cases h : P S <;> simp [V, h]
  have hsub (S) : V S ⊆ D S := by by_cases h : P S <;> simp [V, h]
  have hv : Pairwise (Function.onFun Disjoint V) := fun i j hij =>
    (hd hij).mono (hsub i) (hsub j)
  have hh : volume U = ∑' S, volume (V S) := by
    rw [he, measure_iUnion hv (fun S => by unfold V; split; exact hm S; exact MeasurableSet.empty)]
  have hfin : ∀ S, volume (V S) ≠ ⊤ := fun S =>
    measure_ne_top_of_subset (by rw [he]; exact Set.subset_iUnion V S) hf
  rw [measureReal_def, hh, ENNReal.tsum_toReal_eq hfin]
  refine (ENNReal.hasSum_toReal (hh ▸ hf : (∑' S, volume (V S)) ≠ ⊤)).congr_fun fun S => ?_
  by_cases h : P S <;> simp [V, h, measureReal_def]

/-- A countable probability law on finite subsets with prescribed summable
marginals, even if infinitely many coordinates are strictly fractional. -/
theorem exists_countable_determinant_mixture {N : ℝ} (x : ℕ → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hs : HasSum x N) :
    ∃ p : Finset ℕ → ℝ, (∀ S, 0 ≤ p S) ∧ HasSum p 1 ∧
      (∀ S, p S ≠ 0 → S.card = ⌊N⌋₊ ∨ S.card = ⌈N⌉₊) ∧
      ∀ i, HasSum (fun S => if i ∈ S then p S else 0) (x i) := by
  let a := fun n => ∑ i ∈ range n, x i
  let jump := fun (i : ℕ) (t : ℝ) => ⌊a i + t⌋₊ < ⌊a (i+1) + t⌋₊
  let D := fun S : Finset ℕ => Set.Ioo (0 : ℝ) 1 ∩ {t | ∀ i, i ∈ S ↔ jump i t}
  have hm (S) : MeasurableSet (D S) := by
    refine measurableSet_Ioo.inter ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => (measurableSet_setOfPred.mpr measurable_const).iff ?_
    exact measurableSet_lt (measurable_const.add measurable_id).nat_floor
      (measurable_const.add measurable_id).nat_floor
  have huniq {S T t} (h : t ∈ D S) (h' : t ∈ D T) : S = T :=
    Finset.ext fun i => (h.2 i).trans (h'.2 i).symm
  have hd : Pairwise (Function.onFun Disjoint D) := fun _ _ h =>
    Set.disjoint_left.mpr fun _ h₁ h₂ => h (huniq h₁ h₂)
  refine ⟨fun S => volume.real (D S), fun _ => measureReal_nonneg, ?_, ?_, ?_⟩
  · have h : ∀ t, t ∈ Set.Ioo (0 : ℝ) 1 ↔ ∃ S, True ∧ t ∈ D S := by
      intro t
      refine ⟨fun ht => ?_, fun ⟨_, _, h⟩ => h.1⟩
      obtain ⟨S, hS, -⟩ := rounded_support hx hs ht
      exact ⟨S, trivial, ht, hS⟩
    simpa [Real.volume_real_Ioo] using sum_fibers hd hm (fun _ => True) h measure_Ioo_lt_top.ne
  · intro S hp
    obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.mpr (show D S ≠ ∅ from fun h =>
      hp (by simp [h]))
    obtain ⟨T, hT, hc⟩ := rounded_support hx hs ht.1
    rw [huniq ht (show t ∈ D T from ⟨ht.1, hT⟩)]
    exact hc
  · intro i
    have h : ∀ t, t ∈ Set.Ioo (0 : ℝ) 1 ∩ {t | jump i t} ↔ ∃ S, i ∈ S ∧ t ∈ D S := by
      intro t
      refine ⟨fun ht => ?_, fun ⟨S, hi, h⟩ => ⟨h.1, (h.2 i).mp hi⟩⟩
      obtain ⟨S, hS, -⟩ := rounded_support hx hs ht.1
      exact ⟨S, (hS i).mpr ht.2, ht.1, hS⟩
    have hstep : a (i+1) = a i + x i := sum_range_succ x i
    have hvol : volume.real (Set.Ioo (0 : ℝ) 1 ∩ {t | jump i t}) = x i := by
      rw [jump_measure (a := a i) (b := a (i+1)) (sum_nonneg fun j _ => (hx j).1)
        (by linarith [(hx i).1]) (by linarith [(hx i).2]), hstep, add_sub_cancel_left]
    exact hvol ▸ sum_fibers hd hm (fun S => i ∈ S) h
      (measure_ne_top_of_subset Set.inter_subset_left measure_Ioo_lt_top.ne)

/-- Every complex real-trace matrix has a determinant law at the two adjacent
counts. No finiteness assumption on the occupied support is needed. -/
theorem DensityMatrix.hasDeterminantMarginals {N : ℝ} (X : DensityMatrix ℂ N) :
    HasDeterminantMarginals X := by
  classical
  let := Denumerable.ofEncodableOfInfinite (ℕ × Fin 2)
  let e := (Denumerable.eqv (ℕ × Fin 2)).symm
  let x : ℕ × Fin 2 → ℝ := fun j => X.occupation j.1 / 2
  have hx : ∀ j, x j ∈ Set.Icc 0 1 := fun j =>
    ⟨div_nonneg (X.occupation_nonneg _) zero_le_two,
      (div_le_one two_pos).mpr (X.occupation_le_two _)⟩
  have hf (i : ℕ) : HasSum (fun s => x (i,s)) (X.occupation i) := by
    have h : ∑ s : Fin 2, x (i,s) = X.occupation i := by
      simp only [x, Fin.sum_univ_two]
      ring
    exact h ▸ hasSum_fintype _
  have hsum : Summable x := by
    refine (summable_prod_of_nonneg (f := x) fun j => (hx j).1).mpr
      ⟨fun i => (hf i).summable, ?_⟩
    simpa only [(hf _).tsum_eq] using X.trace.summable
  have hs : HasSum x N := by
    rw [← (hsum.hasSum.prod_fiberwise hf).unique X.trace]
    exact hsum.hasSum
  obtain ⟨p, hp, h1, hc, hm⟩ := exists_countable_determinant_mixture (x ∘ e)
    (fun i => hx (e i)) (e.hasSum_iff.mpr hs)
  refine HasDeterminantMarginals.of_countable (fun S => S.map e.toEmbedding) p hp h1
    (fun S hS => by simpa using hc S hS) fun i s => ?_
  simpa only [mem_map_equiv, Function.comp_apply, Equiv.apply_symm_apply, x]
    using hm (e.symm (i,s))

end MolecularGround.Fractional
