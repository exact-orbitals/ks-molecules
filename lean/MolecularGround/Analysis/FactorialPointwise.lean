module
public import MolecularGround.Analysis.WordFourierBound
public import MolecularGround.Analysis.WordDerivativeNorm
public import MolecularGround.Analysis.LocalFactorialEstimate
open MeasureTheory Filter Topology Metric
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma tsupport_partialWord_subset (f : EuclideanSpace ℝ ι → ℂ) (w : List ι) :
    tsupport (partialWord w f) ⊆ tsupport f := by
  induction w with
  | nil => exact Set.Subset.rfl
  | cons i w ih => exact (tsupport_partialDeriv (partialWord w f) i).trans ih

lemma l2NormOn_univ_eq_of_zero_outside {S : Set (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → ℂ} (hf : MemLp f 2 volume)
    (hs : ∀ x ∉ S, f x=0) :
    l2NormOn Set.univ f = l2NormOn S f := by
  apply (sq_eq_sq₀ (l2NormOn_nonneg _ _) (l2NormOn_nonneg _ _)).1
  rw [l2NormOn_sq (hf.restrict _),l2NormOn_sq (hf.restrict _),setIntegral_univ]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hs x hx])

lemma exists_finite_word_bound {a : EuclideanSpace ℝ ι → ℂ} (ha : IsTest a) (q : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v : List ι, v.length ≤ q → ∀ x, ‖partialWord v a x‖ ≤ D := by
  choose B hB using fun (k : Fin (q+1)) (p : Fin k.val → ι) =>
    (ha.partialWord (List.ofFn p)).compact.exists_bound_of_continuous
      (ha.partialWord (List.ofFn p)).smooth.continuous
  refine ⟨∑ k : Fin (q+1), ∑ p : Fin k.val→ι, |B k p|,by positivity,fun v hv x => ?_⟩
  let k : Fin (q+1) := ⟨v.length,by omega⟩
  let p : Fin k.val → ι := v.get
  have h := hB k p x
  change ‖partialWord (List.ofFn v.get) a x‖ ≤ B k p at h
  rw [List.ofFn_get] at h
  have hp : |B k p| ≤ ∑ t : Fin k.val→ι, |B k t| :=
    Finset.single_le_sum (f:=fun t : Fin k.val→ι => |B k t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
  have hk : (∑ t : Fin k.val→ι, |B k t|) ≤ ∑ j : Fin (q+1), ∑ t : Fin j.val→ι, |B j t| :=
    Finset.single_le_sum (f:=fun j : Fin (q+1) => ∑ t : Fin j.val→ι, |B j t|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  exact h.trans ((le_abs_self _).trans (hp.trans hk))

lemma splitWord_length (w : List ι) : (splitWord w).length=2^w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [splitWord,ih,pow_succ,Nat.mul_two]

lemma factorial_shift_bound (n q : ℕ) :
    ((n+q).factorial:ℝ) ≤ (2:ℝ)^(n+q)*(n.factorial:ℝ)*(q.factorial:ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n:=n+q) (k:=n) (by omega)
  rw [show n+q-n=q by omega] at h
  have hh := Nat.choose_le_two_pow (n+q) n
  exact_mod_cast (h ▸ Nat.mul_le_mul_right q.factorial (Nat.mul_le_mul_right n.factorial hh))

/-- L² factorial estimates on a quarter ball give pointwise factorial estimates on an eighth ball,
with only dimension-dependent loss. The center is fixed at zero; translation/scaling is external. -/
theorem exists_pointwise_factorial_bound (B : ℝ) (hB : 1 ≤ B) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ (f : EuclideanSpace ℝ ι → ℂ), IsTest f →
      ∀ U : ℝ, 0 ≤ U →
      (∀ w : List ι, l2NormOn (ball 0 (1/4)) (partialWord w f) ≤
        U*B^w.length*(w.length.factorial:ℝ)) →
      ∀ x ∈ ball 0 (1/8), ∀ w : List ι, ‖partialWord w f x‖ ≤
        K*U*D^w.length*(w.length.factorial:ℝ) := by
  obtain ⟨m,A,hA,hEval⟩ := exists_test_word_evaluation_bound (ι:=ι)
  let q := 2*m
  obtain ⟨K₀,hK₀,hcut⟩ := exists_quantitative_ball_cutoff (ι:=ι)
  obtain ⟨a,ha,has,ha1,haone,-⟩ := hcut 0 (1/8) (1/4) (by norm_num) (by norm_num)
  let c : EuclideanSpace ℝ ι → ℂ := fun x => (a x : ℂ)
  have hc : IsTest c := by
    refine ⟨Complex.ofRealCLM.contDiff.comp ha.smooth, ?_⟩
    exact ha.compact.comp_left Complex.ofReal_zero
  have hcs : tsupport c ⊆ ball (0:EuclideanSpace ℝ ι) (1/4) := by
    apply (closure_minimal ?_ (isClosed_tsupport a)).trans has
    intro x hx
    by_contra hn
    exact hx (by simp [c,image_eq_zero_of_notMem_tsupport hn])
  obtain ⟨L,hL,hLbound⟩ := exists_finite_word_bound hc q
  let G := (2*B)^q*(q.factorial:ℝ)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let K := 1 + A*(2:ℝ)^q*L*G
  refine ⟨K,2*B,by dsimp [K]; positivity,by linarith,
    fun f hf U hU hword x hx w => ?_⟩
  let g := fun y => c y * partialWord w f y
  have hg := (hf.partialWord w).complex_mul_left hc.smooth
  let Q := U*(2*B)^w.length*(w.length.factorial:ℝ)*G
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hprod (p : List ι × List ι) {v : List ι} (hv : v.length ≤ q) (hp : p ∈ splitWord v) :
      l2NormOn Set.univ (fun y => partialWord p.1 c y * partialWord p.2 (partialWord w f) y) ≤ L*Q := by
    have hlen := splitWord_length_add hp
    have hp1 : p.1.length ≤ q := by omega
    have hp2 : p.2.length ≤ q := by omega
    have htt := ((hf.partialWord w).partialWord p.2).complex_mul_left (contDiff_partialWord hc.smooth p.1)
    have hmem := htt.memLp
    rw [l2NormOn_univ_eq_of_zero_outside hmem (S:=ball (0:EuclideanSpace ℝ ι) (1/4))
      (fun y hy => by
        have hn : y ∉ tsupport (partialWord p.1 c) :=
          fun h => hy (hcs (tsupport_partialWord_subset c p.1 h))
        simp [image_eq_zero_of_notMem_tsupport hn])]
    apply (l2NormOn_mul_le measurableSet_ball hL (fun y _ => hLbound p.1 hp1 y)
      (hmem.restrict _) (((hf.partialWord w).partialWord p.2).memLp |>.restrict _)).trans
    apply mul_le_mul_of_nonneg_left _ hL
    rw [← partialWord_append]
    apply (hword (p.2++w)).trans
    simp only [List.length_append]
    have hpow : B^(p.2.length+w.length) ≤ B^(q+w.length) :=
      pow_le_pow_right₀ hB (by omega)
    have hfac : ((p.2.length+w.length).factorial:ℝ) ≤ ((w.length+q).factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : p.2.length+w.length ≤ w.length+q)
    have hh := mul_le_mul hpow hfac (by positivity) (by positivity)
    have hhh := mul_le_mul_of_nonneg_left hh hU
    have hfshift := factorial_shift_bound w.length q
    calc
      U*B^(p.2.length+w.length)*↑(p.2.length+w.length).factorial ≤ U*(B^(q+w.length)*↑(w.length+q).factorial) := by linarith
      _ ≤ U*(B^(q+w.length)*((2:ℝ)^(w.length+q)*(w.length.factorial:ℝ)*(q.factorial:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfshift (by positivity)) hU
      _ = Q := by dsimp [Q,G]; rw [pow_add B q, pow_add (2:ℝ) w.length, mul_pow,mul_pow]; ring
  have hGword (v : List ι) (hv : v.length ≤ q) :
      l2NormOn Set.univ (partialWord v g) ≤ (2:ℝ)^q*L*Q := by
    change l2NormOn Set.univ (partialWord v (fun y => c y*partialWord w f y)) ≤ _
    rw [partialWord_mul hc.smooth (hf.partialWord w).smooth]
    apply (l2NormOn_list_sum_le _ (fun k hk => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hk
      have ht := ((hf.partialWord w).partialWord p.2).complex_mul_left (contDiff_partialWord hc.smooth p.1)
      exact ht.memLp.restrict _)).trans
    rw [List.map_map]
    have hsum (ps : List (List ι × List ι)) (hs : ∀ p ∈ ps, p ∈ splitWord v) :
        (ps.map (fun p => l2NormOn Set.univ (fun y => partialWord p.1 c y *
          partialWord p.2 (partialWord w f) y))).sum ≤ (ps.length:ℝ)*(L*Q) := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
        have hh := hprod p hv (hs p List.mem_cons_self)
        have hi := ih fun t ht => hs t (List.mem_cons_of_mem p ht)
        nlinarith
    refine (hsum _ (fun p hp => hp)).trans ?_
    rw [splitWord_length,Nat.cast_pow,Nat.cast_ofNat]
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hv
    nlinarith [mul_le_mul_of_nonneg_right hp (mul_nonneg hL hQ)]
  have he := hEval g hg ((2:ℝ)^q*L*Q) (by positivity) hGword x
  change ‖c x*partialWord w f x‖ ≤ _ at he
  have hx1 : c x=1 := by simp [c,haone x (ball_subset_closedBall hx)]
  rw [hx1,one_mul] at he
  apply he.trans
  dsimp [K,Q]
  nlinarith [show 0 ≤ U*(2*B)^w.length*(w.length.factorial:ℝ) by positivity]

end MolecularGround
