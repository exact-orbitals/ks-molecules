module
public import MolecularGround.Analysis.ExteriorEstimate
public import MolecularGround.Analysis.WeightedEnergy
open MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal InnerProductSpace Laplacian
@[expose] public noncomputable section
namespace MolecularGround

variable {n : ℕ}
variable {u l : Config n→ℂ} {g : Fin n × Fin 3 → Config n→ℂ}

/-- The attraction is small when every electron is far from the nuclei. For electrons near
nuclei the singular part can be absorbed into the kinetic energy; repulsion only helps. -/
lemma exists_multi_potential_le (mol : Molecule) {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ x : Config n,
      -mol.coulombEnergy x ≤ ε*(∑ j, ∑ a, ‖pos x j-mol.position a‖⁻¹^2) +
        (n:ℝ)*η + C*(∑ j, if ‖pos x j‖<R then (1:ℝ) else 0) := by
  obtain ⟨C,R,hC,hV⟩ := exists_potential_le mol hε hη
  refine ⟨C,R,hC,fun x => ?_⟩
  have h1 : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, if j<k then 1/dist (pos x j) (pos x k) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have h2 := Finset.sum_le_sum (s:=Finset.univ) (fun j : Fin n => fun _ => hV (pos x j))
  have h3 : (∑ j : Fin n, if ‖pos x j‖ < R then C else 0) =
      C*(∑ j : Fin n, if ‖pos x j‖ < R then (1:ℝ) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,h3] at h2
  rw [Molecule.coulombEnergy]
  linarith

lemma IsBoundedSmooth.sum_integral_sq_le_config {a : Config n→ℝ} {t : ℝ}
    (ha : IsBoundedSmooth a) (hu : MemLp u 2 volume)
    (hat : ∀ x, ∑ i, partialDeriv i a x ^ 2 ≤ t^2*a x^2) :
    ∑ i, ∫ x, ‖partialDeriv i a x • u x‖ ^ 2 ≤ t^2*∫ x, ‖a x • u x‖^2 := by
  have h1 := fun i => (ha.memLp_deriv hu i).integrable_norm_pow two_ne_zero
  rw [← integral_const_mul,← integral_finsetSum _ fun i _ => h1 i]
  refine integral_mono (integrable_finsetSum _ fun i _ => h1 i)
    (((ha.memLp hu).integrable_norm_pow two_ne_zero).const_mul _) fun x => ?_
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hat x) (sq_nonneg _)

/-- Uniform Agmon estimate with an error term only where at least one electron is near the
nuclei. This works for signed or complex functions, with no spin assumptions. -/
theorem exists_multi_exterior_estimate (mol : Molecule) (n : ℕ) {L t : ℝ}
    (h : t^2/2 < -L) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ {u l : Config n→ℂ} {g : Fin n × Fin 3 → Config n→ℂ},
      HasH2Laplacian u g l → ∀ {a : Config n→ℝ}, IsBoundedSmooth a →
      (∀ x, ∑ i, partialDeriv i a x^2 ≤ t^2*a x^2) →
      (∑ i, ∫ x, ‖mulGradient a u g i x‖^2) + ∫ x, ‖a x • u x‖^2 ≤
        C*((∫ x, ‖a x • mol.shifted L u l x‖^2) +
           ∑ j : Fin n, ∫ x in {x : Config n | ‖pos x j‖ < R}, ‖a x • u x‖^2) := by
  let δ := (-2*L-t^2)/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ε := 1/(16*((n:ℝ)*mol.numNuclei+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  let η := δ/(2*(n+1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨B,R,hB,hV⟩ := exists_multi_potential_le (n:=n) mol hε hη
  refine ⟨(2+1/(2*δ))*(1/δ+2*B),R,by positivity,fun {u l g} hu {a} ha hat => ?_⟩
  set G := ∑ i, ∫ x, ‖mulGradient a u g i x‖^2
  set M := ∫ x, ‖a x • u x‖^2
  set S := ∫ x, ‖a x • mol.shifted L u l x‖^2
  set J := ∑ j : Fin n, ∫ x in {x : Config n | ‖pos x j‖<R}, ‖a x • u x‖^2
  have hG : 0 ≤ G := by positivity
  have hM : 0 ≤ M := by positivity
  have hS : 0 ≤ S := by positivity
  have hJ : 0 ≤ J := by positivity
  have hw := hu.hasH1Gradient.mul ha
  have hsource := ha.memLp (hu.memLp_shifted (mol:=mol) (E:=L))
  have iM := hw.memLp.integrable_norm_pow two_ne_zero
  have iS := hsource.integrable_norm_pow two_ne_zero
  have iK := fun j a => ((hw.hardy_nucleus j (mol.position a)).1).integrable_norm_pow two_ne_zero
  have hmeas (j : Fin n) : MeasurableSet {x : Config n | ‖pos x j‖ < R} :=
    measurableSet_lt (continuous_pos j).norm.measurable measurable_const
  have iJ := fun j : Fin n => iM.indicator (hmeas j)
  let K := ∑ j, ∑ b, ∫ x, ‖‖pos x j-mol.position b‖⁻¹ • a x • u x‖^2
  have hK : 2*ε*K ≤ G/2 := by
    have h1 : K ≤ (n:ℝ)*mol.numNuclei*(4*G) := by
      calc
        K ≤ ∑ _j : Fin n, ∑ _b : Fin mol.numNuclei, 4*G :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => (hw.hardy_nucleus j (mol.position b)).2
        _ = _ := by simp; ring
    have h2 : 2*ε*((n:ℝ)*mol.numNuclei*4) ≤ 1/2 := by
      dsimp [ε]
      rw [show 2*(1/(16*((n:ℝ)*mol.numNuclei+1)))*((n:ℝ)*mol.numNuclei*4) = (8*(n:ℝ)*mol.numNuclei)/(16*((n:ℝ)*mol.numNuclei+1)) by ring]
      apply (div_le_iff₀ (by positivity : 0<16*((n:ℝ)*mol.numNuclei+1))).2
      nlinarith [show 0≤(n:ℝ)*mol.numNuclei by positivity]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤2*ε by positivity),
      mul_le_mul_of_nonneg_right h2 hG]
  have hpoint (x : Config n) :
      -⟪a x • l x,a x • u x⟫_ℝ ≤ 1/δ*‖a x • mol.shifted L u l x‖^2 +
      (δ+2*(n:ℝ)*η+2*L)*‖a x • u x‖^2 +
      2*ε*(∑ j, ∑ b, ‖‖pos x j-mol.position b‖⁻¹ • a x • u x‖^2) +
      2*B*(∑ j : Fin n, ({x : Config n | ‖pos x j‖<R}).indicator (fun x => ‖a x • u x‖^2) x) := by
    have h4 : -⟪a x • l x,a x • u x⟫_ℝ =
        2*(-mol.coulombEnergy x+L)*‖a x • u x‖^2 +
        2*⟪a x • mol.shifted L u l x,a x • u x⟫_ℝ := by
      rw [Molecule.shifted,← real_inner_self_eq_norm_sq]
      simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left]
      ring
    have h5 := real_inner_le_norm (a x • mol.shifted L u l x) (a x • u x)
    have h6 : 2*⟪a x • mol.shifted L u l x,a x • u x⟫_ℝ ≤
        1/δ*‖a x • mol.shifted L u l x‖^2+δ*‖a x • u x‖^2 := by
      have hsq : 0 ≤ 1/δ*(‖a x • mol.shifted L u l x‖-δ*‖a x • u x‖)^2 := by positivity
      have he : 1/δ*(‖a x • mol.shifted L u l x‖-δ*‖a x • u x‖)^2 =
          1/δ*‖a x • mol.shifted L u l x‖^2+δ*‖a x • u x‖^2-
          2*(‖a x • mol.shifted L u l x‖*‖a x • u x‖) := by field_simp; ring
      rw [he] at hsq
      linarith
    have hp := mul_le_mul_of_nonneg_right (hV x) (sq_nonneg ‖a x • u x‖)
    have h7 : (∑ j, ∑ b, ‖‖pos x j-mol.position b‖⁻¹ • a x • u x‖^2) =
        (∑ j, ∑ b, ‖pos x j-mol.position b‖⁻¹^2)*‖a x • u x‖^2 := by
      simp only [norm_smul (‖pos x _ -mol.position _‖⁻¹),mul_pow,norm_inv,norm_norm,Finset.sum_mul]
    have h8 : (∑ j : Fin n, ({x : Config n | ‖pos x j‖<R}).indicator (fun x => ‖a x • u x‖^2) x) =
        (∑ j : Fin n, if ‖pos x j‖<R then (1:ℝ) else 0)*‖a x • u x‖^2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : ‖pos x j‖<R <;> simp [h]
    rw [h4,h7,h8]
    nlinarith
  have iKsum := integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun b _ => iK j b
  have iJsum := integrable_finsetSum Finset.univ fun j _ => iJ j
  have iSum := (((iS.const_mul (1/δ)).add (iM.const_mul (δ+2*(n:ℝ)*η+2*L))).add (iKsum.const_mul (2*ε))).add (iJsum.const_mul (2*B))
  have hInt := integral_mono ((integrable_inner_of_memLp (ha.memLp hu.memLp_laplacian) hw.memLp).neg) iSum hpoint
  rw [integral_neg', integral_add' (((iS.const_mul (1/δ)).add (iM.const_mul (δ+2*(n:ℝ)*η+2*L))).add (iKsum.const_mul (2*ε))) (iJsum.const_mul (2*B)),
    integral_add' ((iS.const_mul (1/δ)).add (iM.const_mul (δ+2*(n:ℝ)*η+2*L))) (iKsum.const_mul (2*ε)),
    integral_add' (iS.const_mul (1/δ)) (iM.const_mul (δ+2*(n:ℝ)*η+2*L))] at hInt
  simp only [integral_const_mul, integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun b _ => iK j b),
    integral_finsetSum _ (fun b _ => iK _ b), integral_finsetSum _ (fun j _ => iJ j),
    integral_indicator (hmeas _)] at hInt
  have hEnergy := hu.sum_integral_sq_mulGradient ha
  have hgrad := ha.sum_integral_sq_le_config hu.hasH1Gradient.memLp hat
  change G = _ at hEnergy
  change _ ≤ t^2*M at hgrad
  change -(∫ x, ⟪a x • l x,a x • u x⟫_ℝ) ≤ 1/δ*S+(δ+2*(n:ℝ)*η+2*L)*M+2*ε*K+2*B*J at hInt
  have hη' : 2*(n:ℝ)*η ≤ δ := by
    dsimp [η]
    have h := (div_le_one (by positivity : 0 < 2*((n:ℝ)+1))).2 (show 2*(n:ℝ)≤2*((n:ℝ)+1) by linarith)
    rw [show 2*(n:ℝ)*(δ/(2*((n:ℝ)+1))) = δ*(2*n/(2*((n:ℝ)+1))) by ring]
    exact mul_le_of_le_one_right hδ.le h
  have hδ' : t^2+4*δ+2*L=0 := by dsimp [δ]; ring
  have hmain : G/2+2*δ*M ≤ 1/δ*S+2*B*J := by
    nlinarith [mul_le_mul_of_nonneg_right hη' hM,hδ']
  have hsum : 1/δ*S+2*B*J ≤ (1/δ+2*B)*(S+J) := by
    nlinarith [mul_nonneg (show 0≤1/δ by positivity) hJ,mul_nonneg (show 0≤2*B by positivity) hS]
  have hfac : G+M ≤ (2+1/(2*δ))*(G/2+2*δ*M) := by
    have he : (2+1/(2*δ))*(G/2+2*δ*M) = G+M+4*δ*M+G/(4*δ) := by field_simp; ring
    rw [he]
    linarith [mul_nonneg (show 0≤4*δ by positivity) hM, div_nonneg hG (show 0≤4*δ by positivity)]
  change G+M ≤ _
  rw [mul_assoc]
  exact hfac.trans (mul_le_mul_of_nonneg_left (hmain.trans hsum) (by positivity))

end MolecularGround
