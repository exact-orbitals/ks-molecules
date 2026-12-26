module
public import MolecularGround.Analysis.LocalFactorialSource
public import MolecularGround.Analysis.AnalyticCoefficientBounds
open MeasureTheory Filter Topology Metric
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nested balls give the high-order L² factorial estimates from uniform analytic
coefficient derivative bounds. This is independent of any complex extension of the solution. -/
theorem exists_local_factorial_L2_bound :
    ∀ M C : ℝ, 0 ≤ M → 0 ≤ C → ∃ B : ℝ, 0 < B ∧
      ∀ (z : EuclideanSpace ℝ ι) (f W : EuclideanSpace ℝ ι → ℂ),
      IsTest f → ContDiff ℝ ∞ W →
      Set.EqOn (Δ f) (fun x => W x*f x) (ball z (1/2)) →
      (∀ v : List ι, ∀ x ∈ ball z (1/2),
        ‖partialWord v W x‖ ≤ M*C^v.length*(v.length.factorial:ℝ)) →
      ∀ w : List ι, l2NormOn (ball z (1/4)) (partialWord w f) ≤
        l2NormOn (ball z (1/2)) f * B^w.length*(w.length.factorial:ℝ) := by
  intro M C hM hC
  obtain ⟨A,hA,hest⟩ := exists_interior_gradient_bound (ι:=ι)
  let K : ℝ := 1+2*C+4*A*(1+2*M)
  have hK : 0 < K := by dsimp [K]; positivity
  have hKC : 2*C ≤ K := by dsimp [K]; linarith [mul_nonneg hA.le (show 0 ≤ 1+2*M by positivity)]
  have hKA : 4*A*(1+2*M) ≤ K := by dsimp [K]; linarith
  refine ⟨K*Real.exp 1,by positivity,fun z f W hf hW heq hcoef w => ?_⟩
  let U := l2NormOn (ball z (1/2)) f
  have hU : 0 ≤ U := l2NormOn_nonneg _ _
  by_cases hw0 : w.length = 0
  · have hw : w = [] := List.length_eq_zero_iff.1 hw0
    subst w
    simp only [partialWord,List.length_nil,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
    exact l2NormOn_mono (ball_subset_ball (by norm_num)) (hf.memLp.restrict _)
  let N := w.length
  have hN : 0 < N := Nat.pos_of_ne_zero hw0
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  let P := K*(N:ℝ)
  have hP : 0 < P := by dsimp [P]; positivity
  let r : ℕ → ℝ := fun j => 1/2-(j:ℝ)/(4*N)
  have h₀ : r 0 = 1/2 := by simp [r]
  have hN' : r N = 1/4 := by dsimp [r]; field_simp; ring
  have hlow (m : ℕ) (hm : m ≤ N) : (1/4:ℝ) ≤ r m := by
    dsimp [r]
    have hm' : (m:ℝ) ≤ N := by exact_mod_cast hm
    have h := (div_le_iff₀ (show 0 < 4*(N:ℝ) by positivity)).2 (show (m:ℝ) ≤ (1/4)*(4*N) by linarith)
    linarith
  have hup (m : ℕ) : r m ≤ (1/2:ℝ) := by dsimp [r]; exact sub_le_self _ (by positivity)
  have hgap (m : ℕ) : r m-r (m+1) = 1/(4*N) := by simp [r,Nat.cast_add]; ring
  have hrec : ∀ m : ℕ, m ≤ N → ∀ v : List ι, v.length ≤ m →
      l2NormOn (ball z (r m)) (partialWord v f) ≤ U*P^v.length := by
    intro m
    induction m with
    | zero =>
      intro hm v hv
      have hv' : v = [] := List.length_eq_zero_iff.1 (by omega)
      subst v
      simp [h₀,partialWord,U]
    | succ m ih =>
      intro hm v hv
      have hm' : m ≤ N := by omega
      have hg := hgap m
      have hδ : 0 < r m-r (m+1) := by rw [hg]; positivity
      have hδ1 : r m-r (m+1) ≤ 1 := by
        rw [hg]; apply (div_le_iff₀ (by positivity)).2
        have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
        nlinarith
      have hsub : ball z (r (m+1)) ⊆ ball z (r m) := ball_subset_ball (by linarith)
      by_cases hv' : v.length ≤ m
      · exact (l2NormOn_mono hsub ((hf.partialWord v).memLp.restrict _)).trans (ih hm' v hv')
      · obtain ⟨i,v',rfl⟩ : ∃ i v', v=i::v' := by cases v with
        | nil => simp at hv'
        | cons i t => exact ⟨i,t,rfl⟩
        have hlen : v'.length=m := by simp at hv hv'; omega
        have hE := hest z (r (m+1)) (r m) (by linarith [hlow (m+1) hm]) (by linarith) hδ1
          (partialWord v' f) (hf.partialWord v') i
        have hCP : (v'.length:ℝ)*C ≤ P/2 := by
          change (v'.length:ℝ)*C ≤ K*(N:ℝ)/2
          have hvN : (v'.length:ℝ) ≤ N := by rw [hlen]; exact_mod_cast hm'
          nlinarith [mul_le_mul_of_nonneg_right hvN hC,
            mul_le_mul_of_nonneg_right hKC hNr.le]
        have hsource := l2NormOn_word_source_le hf hW
          (heq.mono (ball_subset_ball (hup m))) v' hM hC hU hP.le hCP
          (fun t ht x hx => hcoef t x (ball_subset_ball (hup m) hx))
          (fun t ht => ih hm' t (by simpa [hlen] using ht))
        have hprev := ih hm' v' (by omega)
        have hfac : A/(r m-r (m+1))*(1+2*M) ≤ P := by
          rw [hg]
          have he : A/(1/(4*(N:ℝ))) = 4*A*N := by field_simp <;> ring
          rw [he]
          dsimp [P]
          nlinarith [mul_le_mul_of_nonneg_right hKA hNr.le]
        change l2NormOn (ball z (r (m+1))) (partialDeriv i (partialWord v' f)) ≤ U*P^(v'.length+1)
        calc
          _ ≤ _ := hE
          _ ≤ A/(r m-r (m+1))*(U*P^v'.length+2*M*U*P^v'.length) :=
            mul_le_mul_of_nonneg_left (add_le_add hprev hsource) (by positivity)
          _ = (A/(r m-r (m+1))*(1+2*M))*(U*P^v'.length) := by ring
          _ ≤ P*(U*P^v'.length) := mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = _ := by rw [pow_succ]; ring
  have hh := hrec N le_rfl w le_rfl
  rw [hN'] at hh
  apply hh.trans
  have hfac : (N:ℝ)^N ≤ (Real.exp 1)^N * (N.factorial:ℝ) := by
    have h := Real.pow_div_factorial_le_exp (N:ℝ) (by positivity) N
    rw [← Real.exp_nat_mul] 
    simp only [mul_one]
    exact (div_le_iff₀ (by positivity : 0 < (N.factorial:ℝ))).1 (by simpa using h)
  change U*(K*(N:ℝ))^w.length ≤ U*(K*Real.exp 1)^w.length*(w.length.factorial:ℝ)
  rw [mul_pow,mul_pow]
  have h := mul_le_mul_of_nonneg_left hfac (show 0 ≤ U*K^N by positivity)
  change U*(K^N*(N:ℝ)^N) ≤ U*(K^N*(Real.exp 1)^N)*(N.factorial:ℝ)
  nlinarith [h]

end MolecularGround
