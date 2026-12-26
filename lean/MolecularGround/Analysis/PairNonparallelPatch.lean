module
public import MolecularGround.Analysis.PairNonparallelTube
open Filter Topology
open scoped InnerProductSpace
@[expose] public noncomputable section
namespace MolecularGround

/-- A nonzero linear determinant in the inner direction has open dense
nonvanishing locus. -/
lemma pairDet_dense (X : R3) (j k : Fin 3) (hj : X j≠0) (hjk : j≠k) :
    Dense {U : Config 1 | X j*pos U 0 k-X k*pos U 0 j≠0} := by
  let L : Config 1 →L[ℝ] ℝ :=
    X j • ((EuclideanSpace.proj k).comp (posL (0:Fin 1))) -
    X k • ((EuclideanSpace.proj j).comp (posL (0:Fin 1)))
  have hL (U : Config 1) : L U=X j*pos U 0 k-X k*pos U 0 j := by
    simp [L,posL_apply]
  let Z : Config 1 := WithLp.toLp 2 (fun p=>if p.2=k then 1 else 0)
  have hZ : L Z≠0 := by
    rw [hL]
    simpa [Z,pos,hjk] using hj
  intro U
  by_cases hU : L U=0
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let t := ε/(2*(‖Z‖+1))
    have ht : 0<t := by dsimp [t]; positivity
    refine ⟨U+t•Z,?_,?_⟩
    · change X j*pos (U+t•Z) 0 k-X k*pos (U+t•Z) 0 j≠0
      rw [←hL,map_add,map_smul,hU,zero_add,smul_eq_mul]
      exact mul_ne_zero ht.ne' hZ
    · rw [dist_comm,dist_eq_norm]
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      dsimp [t]
      have hZ' := norm_nonneg Z
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith
  · exact subset_closure (by simpa [←hL] using hU)

lemma pairDet_open (X : R3) (j k : Fin 3) :
    IsOpen {U : Config 1 | X j*pos U 0 k-X k*pos U 0 j≠0} := by
  let L : Config 1 →L[ℝ] ℝ :=
    X j • ((EuclideanSpace.proj k).comp (posL (0:Fin 1))) -
    X k • ((EuclideanSpace.proj j).comp (posL (0:Fin 1)))
  have hL (U : Config 1) : L U=X j*pos U 0 k-X k*pos U 0 j := by
    simp [L,posL_apply]
  change IsOpen (L ⁻¹' {0}ᶜ)
  exact isClosed_singleton.isOpen_compl.preimage L.continuous

/-- A nonempty open direction patch with all outer positions nonzero can
be shrunk to a nonparallel patch without losing nonemptiness. -/
theorem pairNonparallel_inter_nonempty {m : ℕ} (hm : 0 < m)
    {W : Set (Config m×Config 1)} (hW : IsOpen W) (hne : W.Nonempty)
    (hpos : ∀ a∈W,∀ ν,pos a.1 ν≠0) :
    (W∩pairNonparallel m).Nonempty := by
  obtain ⟨⟨X,U⟩,ha⟩ := hne
  have hp (ν : Fin m) : ∃ j : Fin 3,pos X ν j≠0 := by
    by_contra! h
    apply hpos (X,U) ha ν
    ext j
    exact h j
  choose J hJ using hp
  let K (ν : Fin m) : Fin 3 := J ν+1
  have hJK (ν : Fin m) : J ν≠K ν := by
    dsimp [K]
    generalize J ν = j
    fin_cases j <;> decide
  let S (ν : Fin m) := {V : Config 1 |
    pos X ν (J ν)*pos V 0 (K ν)-pos X ν (K ν)*pos V 0 (J ν)≠0}
  have hSd (ν : Fin m) : Dense (S ν) := pairDet_dense _ _ _ (hJ ν) (hJK ν)
  have hSo (ν : Fin m) : IsOpen (S ν) := pairDet_open _ _ _
  have hfin (s : Finset (Fin m)) : Dense (⋂ ν∈s,S ν) ∧ IsOpen (⋂ ν∈s,S ν) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hSd j).inter_of_isOpen_left ih.1 (hSo j),(hSo j).inter ih.2⟩
  let V := {v : Config 1 | (X,v)∈W}
  have hVo : IsOpen V := hW.preimage (continuous_const.prodMk continuous_id)
  have hVn : V.Nonempty := ⟨U,ha⟩
  obtain ⟨v,hv,hvS⟩ := (hfin Finset.univ).1.inter_open_nonempty V hVo hVn
  have hh (ν : Fin m) : v∈S ν := by simpa [Set.mem_iInter] using (Set.mem_iInter.mp hvS ν)
  have hX : X≠0 := by
    intro he
    have hj := hJ ⟨0,hm⟩
    simp [he,pos] at hj
  have hv0 : v≠0 := by
    intro he
    have h := hh ⟨0,hm⟩
    simp [S,he,pos] at h
  exact ⟨(X,v),hv,⟨hX,hv0,fun ν=>⟨J ν,K ν,hh ν⟩⟩⟩

end MolecularGround
