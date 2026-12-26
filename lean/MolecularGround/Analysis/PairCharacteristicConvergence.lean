module
public import MolecularGround.Analysis.PairCharacteristicEvaluation
public import MolecularGround.Analysis.PairGeneratingSeries
public import MolecularGround.Analysis.PairLogDegree
open MvPolynomial Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

def pairCharacteristicSum (D d τ : ℝ) (c : ℕ→PairLogPolynomial) (t : ℝ) : ℂ :=
  ∑' n,pairCharacteristicTerm D d τ c n t

/-- Convergence of a characteristic sum at any point in the
small geometric radius, with arbitrary fixed characteristic log. -/
lemma pairCharacteristicTerm_summable (D d τ : ℝ) (c : ℕ→PairLogPolynomial)
    {K : ℕ} (hK : ∀ n,(c n).totalDegree≤K)
    {A B t : ℝ} (hA : 0≤A) (hB : 0<B) (ht : 0<t) (hBt : B*t<1)
    (hg : ∀ n,pairLogNorm (c n)≤A*B^n) :
    Summable (pairCharacteristicTerm D d τ c · t) := by
  let a := pairCharacteristicInnerLog D d τ t
  let b := pairCharacteristicOuterLog D d τ t
  let M := max 1 (max |a| |b|)
  let L := ((K+1:ℕ):ℝ)^2*M^(2*K)
  have hM : 1≤M := le_max_left _ _
  have hL : 0≤L := by dsimp [L]; positivity
  have h (n : ℕ) : ‖pairLogEval a b (c n)‖≤(L*A)*B^n := by
    exact ((pairLogEval_norm_le_grid _ (hK n) hM
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))).trans
      (mul_le_mul_of_nonneg_left (hg n) hL)).trans_eq (by ring)
  exact pairPowerTerm_summable _ (mul_nonneg hL hA) hB ht.le hBt h

/-- Termwise differentiation on the characteristic branch, justified by
one uniform geometric majorant on a compact positive-radius subinterval.
This concerns the convergent scalar germ. -/
theorem pairCharacteristicSum_hasDerivAt (D d τ : ℝ) (hD : 0<D) (hd : 0<d)
    (c : ℕ→PairLogPolynomial) {K : ℕ} (hK : ∀ n,(c n).totalDegree≤K)
    {A B t : ℝ} (hA : 0≤A) (hB : 0<B) (ht : 0<t)
    (ht' : t<d/(2*D)) (hBt : 2*B*t<1)
    (hg : ∀ n,pairLogNorm (c n)≤A*B^n) :
    HasDerivAt (pairCharacteristicSum D d τ c)
      (((d-D*t)*t)⁻¹ • ∑' n,pairCharacteristicTermNumerator D d τ c n t) t := by
  let R := min (d/(2*D)) (1/(2*B))
  have hR : 0<R := lt_min (by positivity) (by positivity)
  have htR : t<R := lt_min ht' ((lt_div_iff₀ (by positivity : 0<2*B)).2 (by nlinarith [hBt]))
  let l := t/2
  let r := (t+R)/2
  have hl : 0<l := by dsimp [l]; positivity
  have htr : t<r := by dsimp [r]; linarith
  have hr : r<R := by dsimp [r]; linarith
  have hlr : l<r := by dsimp [l]; linarith
  have htl : t∈Set.Ioo l r := ⟨by dsimp [l]; linarith,htr⟩
  have hrD : r<d/(2*D) := hr.trans_le (min_le_left _ _)
  have hrB : 2*B*r<1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0<2*B)).1 (hr.trans_le (min_le_right _ _))
  have hrd : r<d/D := hrD.trans (by
    apply (div_lt_div_iff₀ (by positivity : 0<2*D) hD).2
    nlinarith)
  have hcontA : ContinuousOn (pairCharacteristicInnerLog D d τ) (Set.Icc l r) :=
    fun x hx=>(pairCharacteristicInnerLog_hasDerivAt hD hd (hl.trans_le hx.1) (hx.2.trans_lt hrd)).continuousAt.continuousWithinAt
  have hcontB : ContinuousOn (pairCharacteristicOuterLog D d τ) (Set.Icc l r) :=
    fun x hx=>(pairCharacteristicOuterLog_hasDerivAt hD hd (hx.2.trans_lt hrd)).continuousAt.continuousWithinAt
  obtain ⟨MA,hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontA
  obtain ⟨MB,hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontB
  let M := max 1 (max MA MB)
  let L := ((K+1:ℕ):ℝ)^2*M^(2*K)
  have hM : 1≤M := le_max_left _ _
  have hL : 0≤L := by dsimp [L]; positivity
  have heval (n : ℕ) (x : ℝ) (hx : x∈Set.Ioo l r) :
      ‖pairLogEval (pairCharacteristicInnerLog D d τ x) (pairCharacteristicOuterLog D d τ x) (c n)‖≤L*(A*B^n) :=
    (pairLogEval_norm_le_grid _ (hK n) hM
      ((by simpa only [Real.norm_eq_abs] using hMA x ⟨hx.1.le,hx.2.le⟩ : |pairCharacteristicInnerLog D d τ x|≤MA).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
      ((by simpa only [Real.norm_eq_abs] using hMB x ⟨hx.1.le,hx.2.le⟩ : |pairCharacteristicOuterLog D d τ x|≤MB).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans
      (mul_le_mul_of_nonneg_left (hg n) hL)
  have hder (k : Fin 2) (n : ℕ) (x : ℝ) (hx : x∈Set.Ioo l r) :
      ‖pairLogEval (pairCharacteristicInnerLog D d τ x) (pairCharacteristicOuterLog D d τ x) (pderiv k (c n))‖≤L*((K:ℝ)*(A*B^n)) := by
    have hdk := (pairLogNorm_pderiv_le (c n) k (hK n)).trans
      (mul_le_mul_of_nonneg_left (hg n) (by positivity : 0≤(K:ℝ)))
    exact (pairLogEval_norm_le_grid _ ((pairPDeriv_degree_le _ _).trans (hK n)) hM
      ((by simpa only [Real.norm_eq_abs] using hMA x ⟨hx.1.le,hx.2.le⟩ : |pairCharacteristicInnerLog D d τ x|≤MA).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
      ((by simpa only [Real.norm_eq_abs] using hMB x ⟨hx.1.le,hx.2.le⟩ : |pairCharacteristicOuterLog D d τ x|≤MB).trans
        ((le_max_right _ _).trans (le_max_right _ _)))).trans
      (mul_le_mul_of_nonneg_left hdk hL)
  let C := (2/(d*l)) * d * L*A*(1+2*(K:ℝ))
  have hC : 0≤C := by dsimp [C]; positivity
  have hbound (n : ℕ) (x : ℝ) (hx : x∈Set.Ioo l r) :
      ‖(((d-D*x)*x)⁻¹) • pairCharacteristicTermNumerator D d τ c n x‖≤C*(2*B*r)^n := by
    have hx0 : 0<x := hl.trans hx.1
    have hxD : D*x<d/2 := by
      have h := (lt_div_iff₀ (by positivity : 0<2*D)).1 (hx.2.trans hrD)
      nlinarith
    have hgap : 0<d-D*x := by linarith
    have hInv : ((d-D*x)*x)⁻¹≤2/(d*l) := by
      have h1 : d*l/2≤(d-D*x)*x :=
        calc
          _ = (d/2)*l := by ring
          _ ≤ (d/2)*x := mul_le_mul_of_nonneg_left hx.1.le (by linarith)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : d/2≤d-D*x) hx0.le
      exact ((inv_le_inv₀ (mul_pos hgap hx0) (by positivity : 0<d*l/2)).2 h1).trans_eq
        (by field_simp [hd.ne',hl.ne'])
    have hn : (n:ℝ)≤(2:ℝ)^n := by
      have hnat : n≤2^n := by
        induction n with
        | zero=>simp
        | succ n ih=>
          rw [pow_succ]
          have hp : 0<(2:ℕ)^n := by positivity
          omega
      exact_mod_cast hnat
    have hpow : (1:ℝ)≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
    unfold pairCharacteristicTermNumerator
    dsimp only
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
    have htriangle :
        ‖(((d-D*x)*n:ℝ) • pairLogEval (pairCharacteristicInnerLog D d τ x) (pairCharacteristicOuterLog D d τ x) (c n)+
          d • pairLogEval (pairCharacteristicInnerLog D d τ x) (pairCharacteristicOuterLog D d τ x) (pderiv 0 (c n))+
          (D*x) • pairLogEval (pairCharacteristicInnerLog D d τ x) (pairCharacteristicOuterLog D d τ x) (pderiv 1 (c n)))‖
          ≤ d*L*A*(1+2*(K:ℝ))*(2*B)^n := by
      refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
      rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (by positivity),abs_of_pos hd,abs_of_pos (mul_pos hD hx0)]
      have h1 := mul_le_mul (show (d-D*x)*(n:ℝ)≤d*(2:ℝ)^n from
        mul_le_mul (by nlinarith : d-D*x≤d) hn (by positivity) hd.le)
        (heval n x hx) (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (hder 0 n x hx) hd.le
      have h3 := mul_le_mul (show D*x≤d by linarith) (hder 1 n x hx)
        (norm_nonneg _) hd.le
      calc
        _ ≤ d*(2:ℝ)^n*(L*(A*B^n))+d*(L*((K:ℝ)*(A*B^n)))+d*(L*((K:ℝ)*(A*B^n))) :=
          add_le_add (add_le_add h1 h2) h3
        _ ≤ _ := by
          rw [mul_pow]
          nlinarith [mul_le_mul_of_nonneg_left hpow (show 0≤d*L*A*(K:ℝ)*B^n by positivity)]
    calc
      _ ≤ (2/(d*l))*(r^n*(d*L*A*(1+2*(K:ℝ))*(2*B)^n)) :=
        mul_le_mul hInv (mul_le_mul (pow_le_pow_left₀ hx0.le hx.2.le n) htriangle (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by dsimp [C]; rw [mul_pow,mul_pow]; ring
  have hgeo : Summable (fun n=>C*(2*B*r)^n) :=
    (summable_geometric_of_norm_lt_one (show ‖2*B*r‖<1 by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact hrB)).mul_left C
  have hsum (x : ℝ) (hx : x∈Set.Ioo l r) : Summable (pairCharacteristicTerm D d τ c · x) :=
    pairCharacteristicTerm_summable D d τ c hK hA hB (hl.trans hx.1)
      (by nlinarith [mul_lt_mul_of_pos_left hx.2 hB,show 0<B*r by positivity]) hg
  have h := hasDerivAt_tsum_of_isPreconnected hgeo isOpen_Ioo isPreconnected_Ioo
    (fun n x hx=>pairCharacteristicTerm_hasDerivAt D d τ hD hd (hl.trans hx.1) (hx.2.trans hrd) c n)
    hbound htl (hsum t htl) htl
  unfold pairCharacteristicSum
  simpa only [Complex.real_smul,tsum_mul_left] using h

end MolecularGround
