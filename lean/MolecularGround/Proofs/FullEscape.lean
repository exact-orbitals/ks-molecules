module

public import MolecularGround.Analysis.ScalarEscapeContact

/-!
# All directions of a complete escape

If all electrons leave in one cone of directions, then they leave at the same rate in every
direction with distinct positions off the origin (`IsEscape.allLeave`). There is only one division
in this case, up to the labels, so one can take `allLeave n`.
-/

open MeasureTheory Set Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace MolecularGround

variable {n m : ℕ}

/-- The division in which all electrons leave. -/
def allLeave (n : ℕ) : Division n n 0 := Equiv.sumEmpty (Fin n) (Fin 0)

lemma leaving_allLeave (x : Config n) : (allLeave n).leaving x = x := by
  ext p
  rfl

lemma join_allLeave (X : Config n) (y : Config 0) : (allLeave n).join X y = X := by
  conv_rhs => rw [← (allLeave n).join_leaving_staying X, leaving_allLeave]
  congr 1
  exact Subsingleton.elim _ _

lemma isDirectionCone_isSeparated (h : {X : Config n | IsSeparated X}.Nonempty) :
    IsDirectionCone {X : Config n | IsSeparated X} where
  isOpen := isOpen_isSeparated
  nonempty := h
  smul_mem t ht X hX := by
    refine ⟨fun i => ?_, fun i k hik => ?_⟩
    · rw [pos_smul]
      exact smul_ne_zero ht.ne' (hX.1 i)
    · change pos (t • X) i ≠ pos (t • X) k
      rw [pos_smul, pos_smul]
      exact fun h1 => hX.2 hik (smul_right_injective _ ht.ne' h1)
  separated X hX := hX

/-- **All directions.** If all electrons leave in one cone of directions, then they leave in every
direction at the same rate. -/
theorem IsEscape.allLeave {mol : Molecule} {E D : ℝ} {Ψ : Spins n → Config n → ℂ}
    {e : Division n m 0} {𝒞 : Set (Config m)} (identity : WeightedIdentity) (hn : 1 ≤ n)
    (h : IsLocalizedEigenvector mol E Ψ) (he : IsEscape Ψ e D 𝒞) :
    IsEscape Ψ (allLeave n) D {X | IsSeparated X} := by
  have hU := isExponentDomain identity hn h
  have hΨ := h.aestronglyMeasurable
  have hD := scalar_escape_rate_eq_bdist hU hΨ hn he
  have hne : {X : Config n | IsSeparated X}.Nonempty := by
    obtain ⟨X, hX⟩ := he.cone.nonempty
    obtain ⟨h1, h2⟩ := he.cone.separated X hX
    refine ⟨e.join X 0, fun i => ?_, fun i k hik => ?_⟩
    · obtain ⟨i | i, rfl⟩ := e.surjective i
      · rw [e.pos_join_inl]
        exact h1 i
      · exact i.elim0
    · obtain ⟨i | i, rfl⟩ := e.surjective i
      · obtain ⟨k | k, rfl⟩ := e.surjective k
        · beta_reduce
          rw [e.pos_join_inl, e.pos_join_inl]
          exact h2 fun h3 => hik (by rw [h3])
        · exact k.elim0
      · exact i.elim0
  refine ⟨he.rate_pos, hn, isDirectionCone_isSeparated hne, he.rate_below, he.rate_above,
    fun σ K _ _ => ⟨1, one_pos, fun ε hε => ?_⟩, fun 𝒞' h1 h2 c hc ε hε => ?_⟩
  · refine ((he.rate_below (D - ε) (by linarith) σ).restrict _).ae_eq (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [leaving_allLeave, show (MolecularGround.allLeave n).staying x = 0 from
      Subsingleton.elim _ _, norm_zero, mul_zero, add_zero]
  · rw [hD]
    refine not_memLp_cone hU hΨ _ (fun X hX => ⟨h1 hX, ?_⟩) h2 hc hε
    filter_upwards [h2.isOpen.mem_nhds hX] with Y hY
    rw [join_allLeave]
    exact scalar_escape_all_contacts hU hΨ hn he Y (h1 hY).1

end MolecularGround
