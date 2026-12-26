module
public import MolecularGround.Analysis.PairLogGrid
public import MolecularGround.Analysis.PairLogCurveDerivative
public import MolecularGround.Analysis.PairPhasePole
open MvPolynomial Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Uniform evaluation bound on a fixed-degree logarithmic grid. -/
lemma pairLogEval_norm_le_grid (p : PairLogPolynomial) {K : ℕ}
    (hp : p.totalDegree≤K) {a b M : ℝ} (hM : 1≤M) (ha : |a|≤M) (hb : |b|≤M) :
    ‖pairLogEval a b p‖≤((K+1:ℕ):ℝ)^2*M^(2*K)*pairLogNorm p := by
  have hM0 : 0≤M := by linarith
  rw [pairLogEval_grid _ hp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i∈Finset.range (K+1),∑ j∈Finset.range (K+1),
      M^(2*K)*pairLogNorm p := by
      apply Finset.sum_le_sum
      intro i hi
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro j hj
      have hiK : i≤K := by simpa using hi
      have hjK : j≤K := by simpa using hj
      rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      have ha' : |a|^i≤M^K := (pow_le_pow_left₀ (abs_nonneg _) ha _).trans (pow_le_pow_right₀ hM hiK)
      have hb' : |b|^j≤M^K := (pow_le_pow_left₀ (abs_nonneg _) hb _).trans (pow_le_pow_right₀ hM hjK)
      calc
        _ ≤ pairLogNorm p*M^K*M^K :=
          mul_le_mul (mul_le_mul (pairLogNorm_coeff_le _ _) ha' (by positivity) (pairLogNorm_nonneg _)) hb'
            (by positivity) (mul_nonneg (pairLogNorm_nonneg p) (pow_nonneg hM0 K))
        _ = _ := by rw [show 2*K=K+K by omega,pow_add]; ring
    _ = _ := by simp [pow_two]; ring

/-- Characteristic logs in the exact order used by the coefficient
polynomials: inner log first and outer log second. -/
def pairCharacteristicOuterLog (D d τ t : ℝ) : ℝ := τ-Real.log (1-D*t/d)
def pairCharacteristicInnerLog (D d τ t : ℝ) : ℝ :=
  pairCharacteristicOuterLog D d τ t+Real.log t

lemma pairCharacteristicOuterLog_hasDerivAt {D d τ t : ℝ}
    (hD : 0<D) (hd : 0<d) (ht : t<d/D) :
    HasDerivAt (pairCharacteristicOuterLog D d τ) (D/(d-D*t)) t := by
  have h := (hasDerivAt_const t τ).sub (pairPhase_logDerivative hD hd ht)
  have hgap : 0<d-D*t := by
    have hh := (lt_div_iff₀ hD).1 ht
    linarith
  convert h using 1
  · rfl
  · field_simp [hD.ne',hgap.ne']
    ring

lemma pairCharacteristicInnerLog_hasDerivAt {D d τ t : ℝ}
    (hD : 0<D) (hd : 0<d) (ht : 0<t) (ht' : t<d/D) :
    HasDerivAt (pairCharacteristicInnerLog D d τ) (d/((d-D*t)*t)) t := by
  have h := (pairCharacteristicOuterLog_hasDerivAt (τ:=τ) hD hd ht').add
    (Real.hasDerivAt_log ht.ne')
  have hgap : 0<d-D*t := by
    have hh := (lt_div_iff₀ hD).1 ht'
    linarith
  convert h using 1
  · rfl
  · field_simp [ht.ne',hgap.ne']
    ring

/-- The exact n-th evaluated characteristic term. -/
def pairCharacteristicTerm (D d τ : ℝ) (c : ℕ→PairLogPolynomial) (n : ℕ) (t : ℝ) : ℂ :=
  (t:ℂ)^n*pairLogEval (pairCharacteristicInnerLog D d τ t) (pairCharacteristicOuterLog D d τ t) (c n)

def pairCharacteristicTermNumerator (D d τ : ℝ) (c : ℕ→PairLogPolynomial) (n : ℕ) (t : ℝ) : ℂ :=
  let a := pairCharacteristicInnerLog D d τ t
  let b := pairCharacteristicOuterLog D d τ t
  (t:ℂ)^n * (((d-D*t)*n:ℝ) • pairLogEval a b (c n)+
    d • pairLogEval a b (pderiv 0 (c n))+(D*t) • pairLogEval a b (pderiv 1 (c n)))

/-- Coefficient-level characteristic derivative after multiplication
by the nonsingular transport factor (d−Dt)t. -/
lemma pairCharacteristicTerm_hasDerivAt (D d τ : ℝ) {t : ℝ}
    (hD : 0<D) (hd : 0<d) (ht : 0<t) (ht' : t<d/D)
    (c : ℕ→PairLogPolynomial) (n : ℕ) :
    HasDerivAt (pairCharacteristicTerm D d τ c n)
      (((d-D*t)*t)⁻¹ • pairCharacteristicTermNumerator D d τ c n t) t := by
  have hgap : 0<d-D*t := by
    have hh := (lt_div_iff₀ hD).1 ht'
    linarith
  have hlog := pairLogEval_curve_hasDerivAt (c n)
    (pairCharacteristicInnerLog_hasDerivAt (τ:=τ) hD hd ht ht')
    (pairCharacteristicOuterLog_hasDerivAt (τ:=τ) hD hd ht')
  have hpow := (hasDerivAt_id t).pow n
  have h := hpow.smul hlog
  convert h using 1
  · funext s
    simp [pairCharacteristicTerm,Complex.real_smul]
  · unfold pairCharacteristicTermNumerator
    dsimp only
    simp only [Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_inv,
      Complex.ofReal_sub,Complex.ofReal_natCast,Pi.pow_apply,Pi.smul_apply,id_eq,mul_one]
    have hgapC : (d:ℂ)-(D:ℂ)*t≠0 := by exact_mod_cast hgap.ne' 
    cases n with
    | zero =>
      simp only [Nat.cast_zero,pow_zero,zero_mul,mul_zero,zero_add,one_mul]
      field_simp [Complex.ofReal_ne_zero.2 ht.ne',hgapC,Complex.ofReal_ne_zero.2 hgap.ne']
      push_cast
      ring
    | succ n =>
      simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
      field_simp [Complex.ofReal_ne_zero.2 ht.ne',hgapC,Complex.ofReal_ne_zero.2 hgap.ne']
      push_cast
      ring

end MolecularGround
