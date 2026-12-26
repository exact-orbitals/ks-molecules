module
public import MolecularGround.Analysis.ContinuumLogStripFunctions
open Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLogStrip_between (a b δ w : ℝ) {i j k : ℕ} (hik : i ≤ k) (hkj : k ≤ j)
    (z : ℂ) (hi : z∈continuumLogStrip a b ((i:ℝ)*δ) w)
    (hj : z∈continuumLogStrip a b ((j:ℝ)*δ) w) :
    z∈continuumLogStrip a b ((k:ℝ)*δ) w := by
  have hi' : a<z.re ∧ z.re<b ∧ |z.im-(i:ℝ)*δ|<w := hi
  have hj' : a<z.re ∧ z.re<b ∧ |z.im-(j:ℝ)*δ|<w := hj
  refine ⟨hi'.1,hi'.2.1,abs_lt.mpr ⟨?_,?_⟩⟩
  all_goals
    have hiB := abs_lt.mp hi'.2.2
    have hjB := abs_lt.mp hj'.2.2
    have hik' : (i:ℝ) ≤ (k:ℝ) := by exact_mod_cast hik
    have hkj' : (k:ℝ) ≤ (j:ℝ) := by exact_mod_cast hkj
    by_cases hδ : 0 ≤ δ
    · have h1 := mul_le_mul_of_nonneg_right hik' hδ
      have h2 := mul_le_mul_of_nonneg_right hkj' hδ
      linarith [hiB.1,hiB.2,hjB.1,hjB.2]
    · have h1 := mul_le_mul_of_nonpos_right hik' (le_of_not_ge hδ)
      have h2 := mul_le_mul_of_nonpos_right hkj' (le_of_not_ge hδ)
      linarith [hiB.1,hiB.2,hjB.1,hjB.2]

/-- Compatible adjacent logarithmic strips glue on the full finite union.
The intermediate-strip property prevents nonadjacent ambiguities. -/
theorem continuumLogStrip_glue (a b δ w M D : ℝ) (N : ℕ) (hM : 0 ≤ M) (hD : 1 ≤ D)
    (H : ℕ → ℂ → ℂ)
    (hA : ∀ n ≤ N, AnalyticOnNhd ℂ (H n) (continuumLogStrip a b ((n:ℝ)*δ) w) ∧
        ∀ z∈continuumLogStrip a b ((n:ℝ)*δ) w,‖H n z‖ ≤ M*D^(n+1))
    (hEq : ∀ n, n+1 ≤ N  →  EqOn (H n) (H (n+1))
      (continuumLogStrip a b ((n:ℝ)*δ) w ∩ continuumLogStrip a b (((n+1:ℕ):ℝ)*δ) w)) :
    ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (⋃ n : Fin (N+1), continuumLogStrip a b ((n.val:ℝ)*δ) w) ∧
      (∀ n ≤ N, EqOn F (H n) (continuumLogStrip a b ((n:ℝ)*δ) w)) ∧
      ∀ z∈⋃ n : Fin (N+1), continuumLogStrip a b ((n.val:ℝ)*δ) w,‖F z‖ ≤ M*D^(N+1) := by
  let S := fun n : ℕ=>continuumLogStrip a b ((n:ℝ)*δ) w
  have hChain (i j : ℕ) (hij : i ≤ j) (hjN : j ≤ N) (z : ℂ) (hi : z∈S i) (hj : z∈S j) : H i z=H j z := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ k hik ih =>
      have hk : z∈S k := continuumLogStrip_between a b δ w hik (Nat.le_succ k) z hi hj
      exact (ih (Nat.le_of_succ_le hjN) hk).trans (hEq k hjN ⟨hk,hj⟩)
  have hAll (i j : ℕ) (hiN : i ≤ N) (hjN : j ≤ N) (z : ℂ) (hi : z∈S i) (hj : z∈S j) : H i z=H j z := by
    rcases le_total i j with hij|hji
    · exact hChain i j hij hjN z hi hj
    · exact (hChain j i hji hiN z hj hi).symm
  classical
  let F : ℂ → ℂ := fun z=>if h : ∃ n : Fin (N+1), z∈S n.val then H (Classical.choose h).val z else 0
  have hF (n : ℕ) (hn : n ≤ N) : EqOn F (H n) (S n) := by
    intro z hz
    have h : ∃ i : Fin (N+1),z∈S i.val := ⟨⟨n,Nat.lt_succ_of_le hn⟩,hz⟩
    unfold F
    rw [dite_eq_left h]
    exact hAll _ n (Nat.le_of_lt_succ (Classical.choose h).isLt) hn z (Classical.choose_spec h) hz
  refine ⟨F,?_,hF,?_⟩
  · intro z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    have hNear : F=ᶠ[𝓝 z] H n.val := by
      filter_upwards [(continuumLogStrip_open a b ((n.val:ℝ)*δ) w).mem_nhds hn] with x hx
      exact hF _ (Nat.le_of_lt_succ n.isLt) hx
    exact ((hA n.val (Nat.le_of_lt_succ n.isLt)).1 z hn).congr hNear.symm
  · intro z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    have h := (hA n.val (Nat.le_of_lt_succ n.isLt)).2 z hn
    rw [hF _ (Nat.le_of_lt_succ n.isLt) hn]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt))) hM)

/-- The connected strip union covers every lifted angle between the first
and last turn. -/
theorem continuumLogStrip_cover (a b δ w : ℝ) (hw : 0<w) (hδ : |δ|<w)
    (N : ℕ) (z : ℂ) (ha : a<z.re) (hb : z.re<b)
    (hmin : min 0 ((N:ℝ)*δ) ≤ z.im) (hmax : z.im ≤ max 0 ((N:ℝ)*δ)) :
    z∈⋃ n : Fin (N+1), continuumLogStrip a b ((n.val:ℝ)*δ) w := by
  induction N with
  | zero =>
    have hz : z.im=0 := by simp at hmin hmax;exact le_antisymm hmax hmin
    exact mem_iUnion.2 ⟨0,⟨ha,hb,by simpa [hz] using hw⟩⟩
  | succ n ih =>
    have hN : (((n+1:ℕ):ℝ)*δ)=(n:ℝ)*δ+δ := by push_cast;ring
    by_cases hsign : 0 ≤ δ
    · have h1 : 0 ≤ (n:ℝ)*δ := by positivity
      have h2 : 0 ≤ ((n+1:ℕ):ℝ)*δ := by positivity
      rw [min_eq_left h2] at hmin
      rw [max_eq_right h2] at hmax
      by_cases h : z.im ≤ (n:ℝ)*δ
      · obtain ⟨k,hk⟩ := mem_iUnion.mp (ih (by simpa [min_eq_left h1] using hmin) (by simpa [max_eq_right h1] using h))
        exact mem_iUnion.2 ⟨⟨k.val,Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩,hk⟩
      · have hh : |z.im-((n+1:ℕ):ℝ)*δ|<w := by
          rw [abs_of_nonpos (sub_nonpos.mpr hmax),hN]
          linarith [abs_le.mp hδ.le,lt_of_not_ge h]
        exact mem_iUnion.2 ⟨⟨n+1,Nat.lt_succ_self _⟩,⟨ha,hb,hh⟩⟩
    · have hsign' : δ ≤ 0 := le_of_not_ge hsign
      have h1 : (n:ℝ)*δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hsign'
      have h2 : ((n+1:ℕ):ℝ)*δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hsign'
      rw [min_eq_right h2] at hmin
      rw [max_eq_left h2] at hmax
      by_cases h : (n:ℝ)*δ ≤ z.im
      · obtain ⟨k,hk⟩ := mem_iUnion.mp (ih (by simpa [min_eq_right h1] using h) (by simpa [max_eq_left h1] using hmax))
        exact mem_iUnion.2 ⟨⟨k.val,Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩,hk⟩
      · have hh : |z.im-((n+1:ℕ):ℝ)*δ|<w := by
          rw [abs_of_nonneg (sub_nonneg.mpr hmin),hN]
          linarith [abs_le.mp hδ.le,lt_of_not_ge h]
        exact mem_iUnion.2 ⟨⟨n+1,Nat.lt_succ_self _⟩,⟨ha,hb,hh⟩⟩

end MolecularGround
