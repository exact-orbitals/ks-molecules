module
public import MolecularGround.Analysis.PairLogNorm
public import MolecularGround.Analysis.GeometricTransportBound
open MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

/-- The exact regular-singular polynomial recurrence has a geometrically
bounded coefficient sequence once its lower-order forcing and the scalar
convolution kernel are geometrically bounded. The single resonant
polynomial is included as finite initial data. -/
theorem pairLogRecurrence_geometric (c g : ℕ→PairLogPolynomial) (d D : ℂ)
    (hd : d≠0) (r i : ℕ) (u : ℕ→ℂ) (K : ℕ)
    (hK : ∀ n,(c n).totalDegree≤K)
    {G U R : ℝ} (hG : 0≤G) (hU : 0≤U) (hR : 0≤R)
    (hg : ∀ n,pairLogNorm (g n)≤G*R^n)
    (hu : ∀ n,‖u n‖≤U*R^n)
    (hrec : ∀ n > i,
      (d*((n:ℂ)-i)) • c n+d • pderiv 0 (c n) =
      g n+D • (((r+n-1:ℕ):ℂ) • c (n-1)-pderiv 1 (c (n-1))) -
        ∑ k∈Finset.range (n-1),u (n-k-1) • c k) :
    ∃ A>0,∃ B>0,∀ n,pairLogNorm (c n)≤A*B^n := by
  let a (n : ℕ) := pairLogNorm (c n)
  have ha : ∀ n,0≤a n := fun n=>pairLogNorm_nonneg _
  have hd' : 0<‖d‖ := norm_pos_iff.2 hd
  let N := i+2*K+1
  let L := 2/‖d‖
  let H : ℝ := r+i+K+1
  let C := L*(G+‖D‖*H+U)
  have hL : 0<L := div_pos (by norm_num) hd'
  have hH : 0≤H := by dsimp [H]; positivity
  have hC : 0≤C := mul_nonneg hL.le (by positivity)
  apply exists_geometric_transport_bound ha hC hR N
  intro n hn
  have hni : i<n+1 := by dsimp [N] at hn; omega
  let M : ℝ := (n:ℝ)+1-i
  have hM : 1≤M := by
    have hi : (i:ℝ)+1≤n+1 := by exact_mod_cast (show i+1≤n+1 by omega)
    dsimp [M]
    linarith
  have hM' : 2*(K:ℝ)≤M := by
    have h : i+2*K≤n+1 := by dsimp [N] at hn; omega
    dsimp [M]
    have hh : (i:ℝ)+2*K≤n+1 := by exact_mod_cast h
    linarith
  have hnorm : ‖d*(((n+1:ℕ):ℂ)-i)‖=‖d‖*M := by
    rw [norm_mul]
    congr 1
    have hnc : (((n+1:ℕ):ℂ)-i)= (M:ℂ) := by dsimp [M]; push_cast; ring
    rw [hnc,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have hinv := pairLogNorm_transport_inverse (c (n+1)) 0 (hK _) (d*(((n+1:ℕ):ℂ)-i)) d
    (by rw [hnorm]; exact mul_pos hd' (by linarith))
    (by rw [hnorm]; nlinarith [mul_le_mul_of_nonneg_left hM' hd'.le])
  rw [hrec _ hni,hnorm] at hinv
  rw [show r+(n+1)-1=r+n by omega] at hinv
  simp only [Nat.add_sub_cancel] at hinv
  have hprev : pairLogNorm (((r+n:ℕ):ℂ) • c n-pderiv 1 (c n))≤
      ((r:ℝ)+n+K)*a n := by
    refine (pairLogNorm_sub_le _ _).trans ?_
    have h1 := pairLogNorm_smul_le ((r+n:ℕ):ℂ) (c n)
    rw [Complex.norm_natCast] at h1
    push_cast at h1
    have h2 := pairLogNorm_pderiv_le (c n) 1 (hK n)
    dsimp [a]
    push_cast
    linarith
  have hconv : pairLogNorm (∑ k∈Finset.range n,u (n+1-k-1) • c k)≤
      U*(∑ k∈Finset.range n,R^(k+1)*a (n-1-k)) := by
    refine (pairLogNorm_sum_le _ _).trans ?_
    rw [Finset.mul_sum,←Finset.sum_range_reflect]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.1 hk
    let j := n-1-k
    have he : n+1-j-1=k+1 := by dsimp [j]; omega
    change pairLogNorm (u (n+1-j-1) • c j)≤U*(R^(k+1)*a j)
    rw [he]
    exact (pairLogNorm_smul_le _ _).trans ((mul_le_mul_of_nonneg_right (hu (k+1)) (ha j)).trans_eq (by ring))
  have hsum : pairLogNorm (g (n+1)+D • (((r+n:ℕ):ℂ) • c n-pderiv 1 (c n)) -
      ∑ k∈Finset.range n,u (n+1-k-1) • c k)≤
      G*R^(n+1)+‖D‖*(((r:ℝ)+n+K)*a n)+
        U*(∑ k∈Finset.range n,R^(k+1)*a (n-1-k)) :=
    (pairLogNorm_sub_le _ _).trans (add_le_add ((pairLogNorm_add_le _ _).trans
      (add_le_add (hg _) ((pairLogNorm_smul_le _ _).trans
        (mul_le_mul_of_nonneg_left hprev (norm_nonneg _))))) hconv)
  have hscale : 2/(‖d‖*M)≤L := by dsimp [L]; apply div_le_div_of_nonneg_left (by norm_num) hd'; nlinarith
  have hprevscale : (2/(‖d‖*M))*((r:ℝ)+n+K)≤L*H := by
    have hH' : (r:ℝ)+n+K≤H*M := by
      dsimp [H,M] at *
      have hle : (i:ℝ)≤n := by exact_mod_cast (show i≤n by dsimp [N] at hn; omega)
      have h1 : 0≤((n:ℝ)-i) := sub_nonneg.2 hle
      nlinarith [mul_nonneg h1 (show 0≤((r:ℝ)+i+K) by positivity)]
    have hm : 0<M := by linarith
    have he : (2/(‖d‖*M))*((r:ℝ)+n+K)=L*(((r:ℝ)+n+K)/M) := by
      dsimp [L]; field_simp [hd'.ne',hm.ne']
    rw [he]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).2 hH') hL.le
  have h := hinv.trans (mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num) (mul_nonneg hd'.le (by linarith))))
  let S := ∑ k∈Finset.range n,R^(k+1)*a (n-1-k)
  have hS : 0≤S := Finset.sum_nonneg fun k _=>mul_nonneg (pow_nonneg hR _) (ha _)
  have h1 := mul_le_mul_of_nonneg_right hscale (mul_nonneg hG (pow_nonneg hR (n+1)))
  have h2 := mul_le_mul_of_nonneg_right hprevscale (mul_nonneg (norm_nonneg D) (ha n))
  have h3 := mul_le_mul_of_nonneg_right hscale (mul_nonneg hU hS)
  change a (n+1)≤C*(R^(n+1)+a n+S)
  dsimp [C]
  change a (n+1)≤(2/(‖d‖*M))*(G*R^(n+1)+‖D‖*(((r:ℝ)+n+K)*a n)+U*S) at h
  have h4 := add_le_add (add_le_add h1 h2) h3
  have h5 : a (n+1)≤L*G*R^(n+1)+L*‖D‖*H*a n+L*U*S := by
    linarith [show (2/(‖d‖*M))*(G*R^(n+1)+‖D‖*(((r:ℝ)+n+K)*a n)+U*S)=
      (2/(‖d‖*M))*(G*R^(n+1))+(2/(‖d‖*M))*((r:ℝ)+n+K)*(‖D‖*a n)+(2/(‖d‖*M))*(U*S) by ring,
      show L*(G*R^(n+1))+L*H*(‖D‖*a n)+L*(U*S)=L*G*R^(n+1)+L*‖D‖*H*a n+L*U*S by ring]
  have hCG : L*G≤L*(G+‖D‖*H+U) := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (norm_nonneg D) hH]) hL.le
  have hCD : L*‖D‖*H≤L*(G+‖D‖*H+U) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hL.le
  have hCU : L*U≤L*(G+‖D‖*H+U) := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (norm_nonneg D) hH]) hL.le
  refine h5.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_right hCG (pow_nonneg hR (n+1)))
      (mul_le_mul_of_nonneg_right hCD (ha n))) (mul_le_mul_of_nonneg_right hCU hS)).trans_eq ?_)
  ring

end MolecularGround
