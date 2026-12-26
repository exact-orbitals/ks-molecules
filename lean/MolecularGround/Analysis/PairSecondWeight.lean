module
public import MolecularGround.Analysis.PairExteriorWeight
public import MolecularGround.Analysis.Exchange
open MeasureTheory
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace ExteriorWeight

lemma memLp_pairMarginal_of_exchange {u : Config 2→ℂ} {ε : ℂ}
    (hε : ‖ε‖=1) (hex : ∀ᵐ x, u (permute (Equiv.swap (0:Fin 2) 1) x) = ε*u x)
    {t : ℝ} (h : MemLp (fun x => Real.exp (t*‖pos x 0‖) • u x) 2 volume)
    (hu : MemLp u 2 volume) :
    MemLp (fun x => Real.exp (t*‖pos x 1‖) • u x) 2 volume := by
  let π := Equiv.swap (0:Fin 2) 1
  have h' := h.comp_measurePreserving (measurePreserving_permute π)
  refine h'.mono ((Real.continuous_exp.comp ((continuous_pos (1:Fin 2)).norm.const_mul t)).aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
  filter_upwards [hex] with x hx
  simp only [Function.comp_apply,pos_permute,π,Equiv.swap_apply_left,norm_smul]
  rw [hx,norm_mul,hε,one_mul]

/-- One positive weight for the second electron, below the rate that is allowed for the first one, if
the Laplacian has this weight. -/
theorem exists_secondWeight (mol : Molecule) {L d β₀ : ℝ} (hd : 0<d) (hβ₀ : 0<β₀)
    (hL : L+d^2/2<0) {u l : Config 2 → ℂ} {g : Fin 2 × Fin 3 → Config 2 → ℂ}
    (hu : HasH2Laplacian u g l) {ε : ℂ} (hε : ‖ε‖=1)
    (hex : ∀ᵐ x, u (permute (Equiv.swap (0:Fin 2) 1) x) = ε*u x)
    (hm : ∀ t, 0≤t → t<d → MemLp (fun x => Real.exp (t*‖pos x 0‖) • u x) 2 volume)
    (hr : ∀ t, 0≤t → t<d → MemLp (fun x => jointWeight t β₀ x • mol.shifted L u l x) 2 volume) :
    ∃ β > 0, ∀ t, 0≤t → t<d →
      MemLp (fun x => jointWeight t β x • u x) 2 volume ∧
      MemLp (fun x => jointWeight t β x • l x) 2 volume := by
  let b := Real.sqrt (-2*L-d^2)/2
  have hb : 0<b := by
    dsimp [b]
    exact div_pos (Real.sqrt_pos.2 (by linarith)) zero_lt_two
  let β := min b (min (d/2) β₀)
  have hβ : 0<β := by dsimp [β]; positivity
  have hβb : β ≤ b := min_le_left _ _
  have hβd : β ≤ d/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hβ₀' : β ≤ β₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨β,hβ,fun t ht htd => ?_⟩
  have hb2 : b^2=(-2*L-d^2)/4 := by
    dsimp [b]
    rw [div_pow,Real.sq_sqrt (by linarith)]
    norm_num
  have htb : (t^2+β^2)/2 < -L := by
    nlinarith [pow_le_pow_left₀ ht htd.le 2,pow_le_pow_left₀ hβ.le hβb 2]
  have hm1 := memLp_pairMarginal_of_exchange hε hex (hm β hβ.le (by linarith)) hu.hasH1Gradient.memLp
  have hr' : MemLp (fun x => jointWeight t β x • mol.shifted L u l x) 2 volume := by
    refine (hr t ht htd).mono ((Real.continuous_exp.comp (((continuous_pos (0:Fin 2)).norm.const_mul t).add
      ((continuous_pos (1:Fin 2)).norm.const_mul β))).aestronglyMeasurable.smul
      (hu.memLp_shifted (mol:=mol) (E:=L)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp only [jointWeight,norm_smul,Real.norm_eq_abs,Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by gcongr)) (norm_nonneg _)
  exact ⟨memLp_pairWeight mol ht hβ.le htb hu (hm t ht htd) hm1 hr',
    memLp_pairWeight_laplacian mol ht hβ.le htb hu (hm t ht htd) hm1 hr'⟩

end ExteriorWeight
end MolecularGround
