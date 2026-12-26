module
public import MolecularGround.Analysis.WordCombinatorics
open scoped BigOperators
@[expose] public noncomputable section
namespace MolecularGround

/-- A scalar majorant for a regular-singular recurrence after division by
its large index. Once forcing and analytic coefficient convolution grow
geometrically, so does the recursively defined sequence. The finite initial
range includes all resonances. -/
theorem exists_geometric_transport_bound {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (N : ℕ)
    (hrec : ∀ n ≥ N, a (n+1) ≤
      C*(R^(n+1) + a n + ∑ k∈Finset.range n,R^(k+1)*a (n-1-k))) :
    ∃ A>0, ∃ B>0, ∀ n, a n≤A*B^n := by
  let B := 1+2*R+4*C
  let A := 1+4*C+∑ k∈Finset.range (N+1),a k
  have hB : 0<B := by dsimp [B]; positivity
  have hB1 : 1≤B := by dsimp [B]; linarith
  have hBR : R≤B/2 := by dsimp [B]; linarith
  have hBC : 4*C≤B := by dsimp [B]; linarith
  have hA : 0<A := by
    dsimp [A]
    have hsum := Finset.sum_nonneg (fun k (_ : k∈Finset.range (N+1))=>ha k)
    linarith
  have hAC : 4*C≤A := by
    dsimp [A]
    linarith [Finset.sum_nonneg fun k (_ : k∈Finset.range (N+1)) => ha k]
  refine ⟨A,hA,B,hB,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n≤N
    · have h1 : a n≤∑ k∈Finset.range (N+1),a k :=
        Finset.single_le_sum (f:=a) (fun k hk => ha k) (Finset.mem_range.2 (by omega))
      have h2 : a n≤A := by dsimp [A]; linarith
      exact h2.trans (le_mul_of_one_le_right hA.le (one_le_pow₀ hB1))
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      have hnN : N≤n := by omega
      have hconv : (∑ k∈Finset.range n,R^(k+1)*a (n-1-k))≤A*B^n := by
        have hk (k : ℕ) (hk : k∈Finset.range n) :
            R^(k+1)*a (n-1-k) ≤ A*B^n*(1/2:ℝ)^(k+1) := by
          have hk' := Finset.mem_range.1 hk
          have hlow := ih (n-1-k) (by omega)
          have hRpow := pow_le_pow_left₀ hR hBR (k+1)
          refine (mul_le_mul hRpow hlow (ha _) (by positivity)).trans_eq ?_
          rw [div_pow,div_eq_mul_inv,show ((2:ℝ)^(k+1))⁻¹ = (1/2:ℝ)^(k+1) by
            rw [← inv_pow]; ring]
          have he : B^(k+1)*B^(n-1-k)=B^n := by
            rw [← pow_add]
            congr 1
            omega
          calc _ = A*(B^(k+1)*B^(n-1-k))*(1/2:ℝ)^(k+1) := by ring
            _ = _ := by rw [he]
        have hgeo : (∑ k∈Finset.range n,(1/2:ℝ)^(k+1)) ≤ 1 := by
          simp only [pow_succ,← Finset.sum_mul]
          linarith [sum_geometric_half n]
        refine (Finset.sum_le_sum hk).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (by positivity) hgeo
      have h1 := hrec n hnN
      have hforce : C*R^(n+1) ≤ A*B^(n+1)/4 := by
        have hR' : R≤B := by linarith
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hR' (n+1)) hC,
          mul_le_mul_of_nonneg_right hAC (pow_nonneg hB.le (n+1))]
      have hlast : C*(a n+(∑ k∈Finset.range n,R^(k+1)*a (n-1-k))) ≤ A*B^(n+1)/2 := by
        have h := mul_le_mul_of_nonneg_left (add_le_add (ih n (Nat.lt_succ_self n)) hconv) hC
        have h' := mul_le_mul_of_nonneg_right hBC (show 0≤A*B^n by positivity)
        rw [pow_succ]
        nlinarith
      have hsum := add_le_add hforce hlast
      rw [show R^(n+1)+a n+∑ k∈Finset.range n,R^(k+1)*a (n-1-k)=
        R^(n+1)+(a n+∑ k∈Finset.range n,R^(k+1)*a (n-1-k)) by abel,mul_add] at h1
      change a (n+1)≤A*B^(n+1)
      linarith [mul_nonneg hA.le (pow_nonneg hB.le (n+1))]

end MolecularGround
