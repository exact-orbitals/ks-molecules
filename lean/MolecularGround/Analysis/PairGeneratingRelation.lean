module
public import MolecularGround.Analysis.PairGeneratingSeries
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Unshifted convolution used in the physical factor t²U(t)B(t). The
first cross multipole is indexed by zero in this particular sequence. -/
def pairCrossConvolution (u c : ℕ→ℂ) (n : ℕ) : ℂ :=
  ∑ k∈Finset.range (n+1),u (n-k)*c k

lemma pairCrossConvolution_shift_two (u c : ℕ→ℂ) (n : ℕ) :
    (if 2≤n then pairCrossConvolution u c (n-2) else 0)=
      ∑ k∈Finset.range (n-1),u (n-k-2)*c k := by
  by_cases hn : 2≤n
  · rw [if_pos hn]
    unfold pairCrossConvolution
    rw [show n-2+1=n-1 by omega]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show n-2-k=n-k-2 by omega]
  · rw [if_neg hn,show n-1=0 by omega]
    simp

/-- Sum the complete scalar evaluated recurrence, preserving both shifts
and the exact Cauchy-product cross interaction. All sums are at a common
convergence point. -/
theorem pairGeneratingRelation (c v w g u : ℕ→ℂ) (t : ℝ)
    (d D : ℝ) (i j₀ : ℕ)
    (hc : Summable fun n=>‖pairPowerTerm c t n‖)
    (hn : Summable (pairPowerTerm (fun n=>(n:ℂ)*c n) t))
    (hv : Summable (pairPowerTerm v t)) (hw : Summable (pairPowerTerm w t))
    (hg : Summable (pairPowerTerm g t))
    (hu : Summable fun n=>‖pairPowerTerm u t n‖)
    (hconv : Summable (pairPowerTerm (pairCrossConvolution u c) t))
    (hrec : ∀ n : ℕ,
      (d:ℂ)*(((n:ℂ)-i)*c n+v n)=g n+
        (if 0<n then (D:ℂ)*(((j₀+n-1:ℕ):ℂ)*c (n-1)-w (n-1)) else 0)-
        ∑ k∈Finset.range (n-1),u (n-k-2)*c k) :
    (d:ℂ)*(pairPowerSum (fun n=>(n:ℂ)*c n) t-(i:ℂ)*pairPowerSum c t+pairPowerSum v t)=
      pairPowerSum g t+(D:ℂ)*(t:ℂ)*((j₀:ℂ)*pairPowerSum c t+
        pairPowerSum (fun n=>(n:ℂ)*c n) t-pairPowerSum w t)-
      (t:ℂ)^2*pairPowerSum u t*pairPowerSum c t := by
  have hc' : Summable (pairPowerTerm c t) := hc.of_norm
  let C := pairPowerSum c t
  let N := pairPowerSum (fun n=>(n:ℂ)*c n) t
  let V := pairPowerSum v t
  let W := pairPowerSum w t
  let G := pairPowerSum g t
  let U := pairPowerSum u t
  let b := fun (n : ℕ)=>(D:ℂ)*(((j₀:ℂ)+(n:ℂ))*c n-w n)
  have hbs : HasSum (pairPowerTerm b t) ((D:ℂ)*((j₀:ℂ)*C+N-W)) := by
    have h := (((hc'.hasSum.mul_left (j₀:ℂ)).add hn.hasSum).sub hw.hasSum).mul_left (D:ℂ)
    convert h using 1
    · funext n
      unfold b pairPowerTerm
      ring
    · rfl
  have hshift := pairPowerSum_shift b t 1 hbs.summable
  have hbval : pairPowerSum b t=(D:ℂ)*((j₀:ℂ)*C+N-W) := hbs.tsum_eq
  rw [hbval,pow_one] at hshift
  have hconvsum : pairPowerSum (pairCrossConvolution u c) t=U*C :=
    (pairPowerSum_convolution u c t hu hc).symm
  have hcross := pairPowerSum_shift (pairCrossConvolution u c) t 2 hconv
  rw [hconvsum] at hcross
  have hleft := ((hn.hasSum.sub (hc'.hasSum.mul_left (i:ℂ))).add hv.hasSum).mul_left (d:ℂ)
  have hright := (hg.hasSum.add hshift).sub hcross
  have he (n : ℕ) :
      (d:ℂ)*(pairPowerTerm (fun n=>(n:ℂ)*c n) t n-
        (i:ℂ)*pairPowerTerm c t n+pairPowerTerm v t n)=
        pairPowerTerm g t n+pairPowerTerm (fun n=>if 1≤n then b (n-1) else 0) t n-
        pairPowerTerm (fun n=>if 2≤n then pairCrossConvolution u c (n-2) else 0) t n := by
    have hh := hrec n
    rw [←pairCrossConvolution_shift_two u c n] at hh
    unfold pairPowerTerm
    dsimp only
    by_cases hn' : 0<n
    · have hnn : 1≤n := by omega
      rw [if_pos hn'] at hh
      rw [if_pos hnn]
      have hncast : ((j₀+n-1:ℕ):ℂ)=(j₀:ℂ)+((n-1:ℕ):ℂ) := by
        rw [show j₀+n-1=j₀+(n-1) by omega,Nat.cast_add]
      rw [hncast] at hh
      unfold b
      linear_combination (t:ℂ)^n*hh
    · have hnn : ¬1≤n := by omega
      rw [if_neg hn'] at hh
      rw [if_neg hnn]
      linear_combination (t:ℂ)^n*hh
  have heq := hleft.unique (hright.congr_fun he)
  change (d:ℂ)*(N-(i:ℂ)*C+V)=G+(t:ℂ)*((D:ℂ)*((j₀:ℂ)*C+N-W))-(t:ℂ)^2*(U*C) at heq
  calc
    _ = _ := heq.trans (by ring)
end MolecularGround
