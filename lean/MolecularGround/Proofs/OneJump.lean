module

public import MolecularGround.Analysis.LevelSystems
public import MolecularGround.Analysis.WeightedOperator

/-!
# One jump

A solution at the level `b` becomes a system of equations for series with coefficients in spaces
with a weight. The weight gets smaller with every step of the system, which makes room for the
polynomials in the operators. The polar parts of the transforms are the solution at the level `b'`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal Real

@[expose] public noncomputable section

namespace MolecularGround

local notation "𝓗" => Lp ℂ 2 (volume : Measure R3)

variable {d : ℕ}

theorem eq_of_toWeighted_eq {t : ℝ} {u v : R3 → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hu' : HasWeight t u) (hv' : HasWeight t v) (h : toWeighted t u = toWeighted t v) : u = v :=
  (hu.ae_eq_iff_eq volume hv).1 (ae_eq_of_toWeighted_eq hu' hv' h)

/-- Weights that decrease and that are allowed at all levels between `b` and `b'`. -/
theorem exists_weights {b b' w : ℝ} (hb : b < 0) (hb' : b' < 0) (hw : 0 < w) : ∃ κ : ℕ → ℝ,
    (∀ j, 0 < κ j) ∧ StrictAnti κ ∧ (∀ j, κ j ≤ w) ∧
      ∀ j, ∀ L ∈ uIcc b b', L < 0 ∧ κ j < √(-2 * L) := by
  have h0 : max b b' < 0 := max_lt hb hb'
  have h1 : 0 < √(-2 * max b b') := Real.sqrt_pos.2 (by linarith)
  set κ₀ := min w (√(-2 * max b b') / 2)
  have h2 : 0 < κ₀ := lt_min hw (half_pos h1)
  have h3 : ∀ j : ℕ, κ₀ / (j + 1) ≤ κ₀ := fun j =>
    div_le_self h2.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  refine ⟨fun j => κ₀ / (j + 1), fun j => by positivity, fun i j hij => ?_, fun j =>
    (h3 j).trans (min_le_left _ _), fun j L hL => ?_⟩
  · exact div_lt_div_of_pos_left h2 (by positivity) (by exact_mod_cast Nat.succ_lt_succ hij)
  · have h4 : L ≤ max b b' := hL.2
    refine ⟨h4.trans_lt h0, (h3 j).trans_lt ((min_le_right _ _).trans_lt ((half_lt_self h1).trans_le
      (Real.sqrt_le_sqrt (by linarith))))⟩

/-- **One jump.** -/
theorem oneJump (hO : OneElectronLevels) (hR : ReducedInverse) : OneJump := by
  intro mol d L b₀ b b' J F hb hb' hbb hL hF
  obtain ⟨w, hw0, hw⟩ := hF.weight
  obtain ⟨N, hN⟩ := hF.bddBelow
  obtain ⟨κ, hκ0, hκ, hκw, hκL⟩ := exists_weights hb hb' hw0
  choose T hT using exists_terms hL N
  have hM : ∀ m n, ∃ M : MvPolynomial (Fin 3) ℂ → 𝓗 →L[ℂ] 𝓗, m < n → ∀ P u, HasWeight (κ m) u →
      HasWeight (κ n) (fun y => evalAt P y • u y) ∧
        toWeighted (κ n) (fun y => evalAt P y • u y) = M P (toWeighted (κ m) u) := fun m n => by
    by_cases h : m < n
    · choose M hM using fun P => exists_mulPolynomial (hκ h) P
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose M hM using hM
  have hR' : ∀ j, ∀ L' ∈ uIcc b b', ∃ P R, IsReducedInverse (operatorPairing mol (κ j))
      (testPairing (κ j)) (L' : ℂ) P R ∧ ∀ f, HasWeight (κ j) f → ∃ v, IsLevelPart mol L' f v ∧
        toWeighted (κ j) v = P (toWeighted (κ j) f) := fun j L' hL' =>
    exists_isReducedInverse hO hR mol (hκL j L' hL').1 (hκ0 j).le (hκL j L' hL').2
  have hFw : ∀ j ≤ J + 1, ∀ r δ k a, HasWeight (κ j) (F j r δ k a) := fun j hj r δ k a =>
    HasWeight.mono (hw j hj r δ k a).1 (hκw j)
  have h0 : ∀ {t}, toWeighted t (0 : R3 → ℂ) = 0 := toWeighted_zero
  -- the system in the spaces with weights, and the new system
  let Fw : ℕ → ℤ → (Fin d →₀ ℕ) → ℤ → ℕ → 𝓗 := fun j r δ k a => toWeighted (κ j) (F j r δ k a)
  have hFeq : ∀ j r δ, j + ∑ i, δ i ≤ J + 1 → ∀ k a, Solves (operatorPairing mol (κ j))
      (testPairing (κ j)) (b : ℂ) (Fw j r δ k a)
      (-seriesDeriv 0 (Fw j r δ) k a - levelSource L T M (b - b₀ : ℝ) Fw j r δ k a) := by
    intro j r δ hj k a
    have hj' : j ≤ J + 1 := (Nat.le_add_right _ _).trans hj
    exact (solves_iff_equation (hκ0 j).le (fun i hi => hFw i (hi.trans hj'))
      (fun i hi => hN i (hi.trans hj')) hT (M := fun m => M m j) (fun i hi => hM i j hi) r δ k a).2
      (hF.equation j hj' r δ k a hj)
  obtain ⟨U, hU⟩ := exists_levelSystem hL hT M hbb (F := Fw)
    (fun j L' hL' => (hR' j L' hL').imp fun _ => Exists.imp fun _ => And.left) (fun r δ => by
      funext k a
      rw [constSeries]
      split_ifs with h
      · rw [h.1, h.2]
      · simp only [Fw, (hF.leading r δ).2 k a (by tauto), h0])
    (fun j hj r hr δ => by
      funext k a
      simp only [Fw, hN j hj r hr, Pi.zero_apply]
      exact h0)
    (fun j hj r δ => (hF.bddAbove j hj r).imp fun n hn k a hka => by
      simp only [Fw, hn δ k a hka, h0]) hFeq
  -- the new series
  have hG : ∀ j r δ k a, ∃ v : R3 → ℂ, (Continuous v ∧ IsWeightedH2 (κ (J + 1)) v) ∧
      HasWeight (κ (j + 1)) v ∧
      (j + ∑ i, δ i ≤ J → toWeighted (κ (j + 1)) v = U (j + 1) r δ k a ∧ (δ = 0 → v 0 = 0)) ∧
      (¬ j + ∑ i, δ i ≤ J → v = 0) := by
    intro j r δ k a
    by_cases hj : j + ∑ i, δ i ≤ J
    swap
    · exact ⟨0, ⟨continuous_zero, isWeightedH2_zero⟩, hasWeight_zero, fun h => absurd h hj,
        fun _ => rfl⟩
    have hj' : j + 1 + ∑ i, δ i ≤ J + 1 := by omega
    obtain ⟨hU1, -, -, -, hU5, -⟩ := hU (j + 1) r δ hj'
    obtain ⟨c, e, he⟩ := exists_regular hR mol (hκ0 (j + 1)).le
    obtain ⟨v, hv, hv2, hvU, hv0⟩ := he b' _ _ (hU1 k a)
    refine ⟨v, ⟨hv, hv2.mono (hκ.antitone (by omega))⟩, hv2.1, fun _ => ⟨hvU, fun hδ => ?_⟩,
      fun h => absurd hj h⟩
    rw [hv0]
    refine hU5 e c (fun k a => ?_) k a
    obtain ⟨u, hu, hu2, huF, hu0⟩ := he b _ _ (hFeq _ r δ hj' k a)
    rw [← hu0, eq_of_toWeighted_eq hu (hF.continuous (j + 1) (by omega) r δ k a) hu2.1
      (hFw _ (by omega) r δ k a) huF, hδ]
    exact hF.zero (j + 1) (by omega) r k a
  choose G hG1 hGw hG2 hG3 using hG
  have hG0 : ∀ {j : ℕ} {r : ℤ} {δ : Fin d →₀ ℕ} {k : ℤ} {a : ℕ},
      (j + ∑ i, δ i ≤ J → U (j + 1) r δ k a = 0) → G j r δ k a = 0 := fun {j r δ k a} h => by
    by_cases hj : j + ∑ i, δ i ≤ J
    · exact eq_of_toWeighted_eq (hG1 j r δ k a).1 continuous_zero (hGw j r δ k a) hasWeight_zero
        (((hG2 j r δ k a hj).1.trans (h hj)).trans h0.symm)
    · exact hG3 j r δ k a hj
  have hGN : ∀ j, ∀ r < N, G j r = 0 := fun j r hr => funext₃ fun δ k a => hG0 fun hj => by
    rw [(hU (j + 1) r δ (by omega)).2.1 hr]
    rfl
  -- the first series
  have hlead : ∀ r δ, ∑ i, δ i ≤ J →
      (∃ v, IsLevelPart mol b' ((L 1).transform (b' - b) (F 0) r δ) v ∧
        G 0 r δ 0 0 = (-1 : ℂ) • v) ∧ ∀ k a, k ≠ 0 ∨ a ≠ 0 → G 0 r δ k a = 0 := by
    intro r δ hδ
    have hδ' : 0 + ∑ i, δ i ≤ J := by rwa [zero_add]
    obtain ⟨P, R, hPR, hPf⟩ := hR' 1 b' right_mem_uIcc
    obtain ⟨h1, h2⟩ := (hU 1 r δ (by omega)).2.2.2.2.2 P R hPR rfl
    refine ⟨?_, fun k a hka => hG0 fun _ => h2 k a hka⟩
    obtain ⟨h3, h4⟩ := LevelOperator.toWeighted_transform (L := L 1) (β := b' - b) (W := F 0)
      (t := κ 0) (t' := κ 1) (fun r δ => hFw 0 (Nat.zero_le _) r δ 0 0) (hN 0 (Nat.zero_le _))
      (hT 1 r δ) (hM 0 1 one_pos)
    obtain ⟨v, hv, hvf⟩ := hPf _ h3
    have hv1 := (isInLevel_iff.1 hv.1).1
    have hv2 := hv.1.hasWeight hO hb' (hκL 1 b' right_mem_uIcc).2
    refine ⟨v, hv, eq_of_toWeighted_eq (hG1 0 r δ 0 0).1 (hv1.const_smul _) (hGw 0 r δ 0 0)
      (hv2.const_smul _) (((hG2 0 r δ 0 0 hδ').1.trans h1).trans ?_)⟩
    refine Eq.trans ?_ (toWeighted_const_smul hv2 (-1)).symm
    rw [neg_one_smul, hvf, h4]
  refine ⟨G, -1, by norm_num, ⟨⟨N, fun j _ => hGN j⟩, fun j _ r => ?_, fun j _ r δ k a =>
    (hG1 j r δ k a).1, ⟨κ (J + 1), hκ0 _, fun j _ r δ k a => (hG1 j r δ k a).2⟩, fun r δ => ?_,
    fun j _ r δ k a hj => ?_, fun j hj r k a => ?_⟩, fun r δ hδ => (hlead r δ hδ).1⟩
  · have h1 : ∀ δ : Fin d →₀ ℕ, ∃ n : ℕ, ∀ (k : ℤ) (a : ℕ), (n : ℤ) < k ∨ n < a →
        G j r δ k a = 0 := fun δ => by
      by_cases hj : j + ∑ i, δ i ≤ J
      · exact (hU (j + 1) r δ (by omega)).2.2.2.1.imp fun n hn k a hka => hG0 fun _ => hn k a hka
      · exact ⟨0, fun k a _ => hG3 j r δ k a hj⟩
    choose n hn using h1
    let D : Finset (Fin d →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => J)
    refine ⟨D.sup n, fun δ k a hka => ?_⟩
    by_cases hj : j + ∑ i, δ i ≤ J
    · have h2 : n δ ≤ D.sup n := Finset.le_sup (Finset.mem_Iic.2 fun i =>
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Nat.le_add_left _ _)).trans hj)
      exact hn δ k a (hka.imp (fun h => by omega) fun h => by omega)
    · exact hG3 j r δ k a hj
  · by_cases hj : ∑ i, δ i ≤ J
    · obtain ⟨⟨v, hv, hGv⟩, h⟩ := hlead r δ hj
      refine ⟨?_, h⟩
      rw [hGv]
      exact mem_levelFunctions.1 ((levelFunctions mol b').smul_mem _ (mem_levelFunctions.2 hv.1))
    · have hj' : ¬ 0 + ∑ i, δ i ≤ J := by rwa [zero_add]
      exact ⟨Or.inl (hG3 0 r δ 0 0 hj'), fun k a _ => hG3 0 r δ k a hj'⟩
  · refine (solves_iff_equation (τ := fun j => κ (j + 1)) (hκ0 (j + 1)).le (fun i _ => hGw i)
      (fun i _ => hGN i) hT (M := fun m => M (m + 1) (j + 1))
      (fun i hi => hM (i + 1) (j + 1) (by omega)) r δ k a).1 ?_
    have hj' : j + 1 + ∑ i, δ i ≤ J + 1 := by omega
    have hGU : ∀ {j r δ}, j + ∑ i, δ i ≤ J →
        (fun k a => toWeighted (κ (j + 1)) (G j r δ k a)) = U (j + 1) r δ := fun hj =>
      funext₂ fun k a => (hG2 _ _ _ k a hj).1
    have h := (hU (j + 1) r δ hj').1 k a
    rw [levelSource, Finset.sum_Icc_succ_top (Nat.le_add_left 1 j),
      Finset.sum_eq_zero (s := T _ _ _) fun x hx => by
        have h1 := hL.sum_le ((hT _ _ _ _).1 hx).1 le_rfl hj'
        rw [Nat.sub_self] at h1 ⊢
        rw [(hU 0 _ _ h1).2.2.1 rfl, iterate_seriesDeriv_zero]
        exact map_zero _, add_zero] at h
    rw [(hG2 j r δ k a hj).1, hGU hj]
    convert h using 3 with i hi
    have hi := (Finset.mem_Icc.1 hi).2
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.sub_add_comm hi, hGU (hL.sum_le ((hT _ _ _ _).1 hx).1 hi hj)]
  · exact (hG2 j r 0 k a (by simpa using hj)).2 rfl

end MolecularGround
