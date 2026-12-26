module
public import MolecularGround.Analysis.PairEndpointTagMatch
open Filter Topology Set
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround.PairEndpointExpression
variable {m k q : ℕ}
local notation "𝓐" => Config m×Config 1

lemma contDiffOn_tagMultipole_pos (mol : Molecule) {C : Set (Config k)}
    (hC : IsDirectionCone C) {h : ℕ} (hh : h≠0) (y : Config q) :
    ContDiffOn ℝ ∞ (fun X=>mol.tagMultipole h X (pos y)) C := by
  obtain ⟨ν, _, f, g, hf, hg, he⟩ := IsSplit.tagMultipole (q:=q) mol hC hh
  have H : ContDiffOn ℝ ∞ (fun X=>∑ i, f i X * (g i y).re) C :=
    ContDiffOn.sum (fun i _=>(hf i).1.mul contDiffOn_const)
  apply H.congr
  intro X hX
  have e := congrArg Complex.re (he X hX y)
  simpa [Complex.re_sum,Complex.mul_re] using e

theorem exists_affineCoefficients {a₀ : Config m × Config 1}
    {C : Set (Config k)} (hC : IsOpenCone C)
    (Q : 𝓐→L[ℝ] Config k) (ha : Q a₀∈C)
    {γ : Config k→ℝ} (hγ : ContDiffOn ℝ ∞ γ C) (j : ℤ)
    (L : PairEndpointExpression 𝓐 a₀) :
    ∃ A B : Fin k×Fin 3→PairEndpointExpression 𝓐 a₀,
      ∀ D d lam : ℝ, ∀ lfun : ℝ→ℝ→ℝ,
      (∀ p : 𝓐×ℝ,∀ τ, L.shifted lam p τ=(lfun (d/D*(1-p.2)) τ:ℂ)) →
      ∀ e, ∀ᶠ p in 𝓝[{p : 𝓐×ℝ | 0<p.2}] (a₀,0), ∀ τ,
      (A e).shifted lam p τ=((partialDeriv e (seriesLogAmplitude γ j (lfun (d/D*(1-p.2)) τ)) (Q p.1):ℝ):ℂ) ∧
      (B e).shifted lam p τ=((partialDeriv e (partialDeriv e (seriesLogAmplitude γ j (lfun (d/D*(1-p.2)) τ))) (Q p.1):ℝ):ℂ) := by
  have h0 : ContDiffOn ℝ ∞ (seriesLogAmplitude γ j 0) C :=
    ((contDiffOn_const.mul hC.contDiffOn_log_norm).sub (hγ.mul hC.contDiffOn_log_norm)).sub
      (contDiffOn_const.mul hγ)
  have comp {φ : Config k→ℝ} (hφ : ContDiffOn ℝ ∞ φ C) :
      ContDiffAt ℝ ∞ (fun a=>φ (Q a)) a₀ :=
    (hφ.contDiffAt (hC.isOpen.mem_nhds ha)).comp a₀ Q.contDiff.contDiffAt
  let A e := affine L (fun a=>partialDeriv e (seriesLogAmplitude γ j 0) (Q a))
    (fun a=>partialDeriv e γ (Q a)) (comp (contDiffOn_partialDeriv hC.isOpen h0 e))
    (comp (contDiffOn_partialDeriv hC.isOpen hγ e))
  let B e := affine L (fun a=>partialDeriv e (partialDeriv e (seriesLogAmplitude γ j 0)) (Q a))
    (fun a=>partialDeriv e (partialDeriv e γ) (Q a))
    (comp (contDiffOn_partialDeriv hC.isOpen (contDiffOn_partialDeriv hC.isOpen h0 e) e))
    (comp (contDiffOn_partialDeriv hC.isOpen (contDiffOn_partialDeriv hC.isOpen hγ e) e))
  refine ⟨A,B,?_⟩
  intro D d lam lfun hl e
  have hnear : ∀ᶠ p : 𝓐×ℝ in 𝓝 (a₀,0), Q p.1∈C :=
    ((Q.continuous.comp continuous_fst).continuousAt.eventually (hC.isOpen.mem_nhds ha))
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p hp hp0 τ
  have hu : p.2≠0 := (show 0<p.2 from hp0).ne'
  have he := partialDeriv_seriesLogAmplitude_affine hC hγ j (lfun (d/D*(1-p.2)) τ) hp e
  have hL := hl p τ
  simp only [shifted] at hL
  constructor
  · simp only [A,shifted,eval_affine _ _ _ _ _ _ hu,hL,he.1,Complex.ofReal_sub,Complex.ofReal_mul]
  · simp only [B,shifted,eval_affine _ _ _ _ _ _ hu,hL,he.2,Complex.ofReal_sub,Complex.ofReal_mul]

end MolecularGround.PairEndpointExpression
