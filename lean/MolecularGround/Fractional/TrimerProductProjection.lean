module

public import MolecularGround.Fractional.SectorReducedProbe
public import MolecularGround.Fractional.SlaterProducts

/-! Orthogonal complement of a normalized product of one-site orbitals. -/

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

variable {n : ℕ} {u v : R3 → ℂ}

private def joinTwo (i : Fin (n+2)) (r : Fin (n+1)) (z : Config n) (y t : R3) :=
  sectorSlotJoin i (y, sectorSlotJoin r (t,z))

private lemma joinTwo_preserving (i : Fin (n+2)) (r : Fin (n+1)) :
    MeasurePreserving (fun p : Config n × R3 × R3 => joinTwo i r p.1 p.2.1 p.2.2)
      (volume.prod (volume.prod volume)) volume :=
  (measurePreserving_sectorSlotJoin i).comp
    (((MeasurePreserving.id volume).prod (measurePreserving_sectorSlotJoin r)).comp
      ((measurePreserving_prodAssoc volume volume volume).comp Measure.measurePreserving_swap))

private lemma pos_second (i : Fin (n+2)) (r : Fin (n+1)) (z : Config n) (y t : R3) :
    pos (joinTwo i r z y t) ((oneLeaves i) (.inr r)) = t := by
  unfold joinTwo
  change pos ((oneLeaves i).join (oneConfig y) (sectorSlotJoin r (t,z))) _ = _
  rw [Division.pos_join_inr, pos_sectorSlotJoin]

private lemma pos_other (i : Fin (n+2)) (r : Fin (n+1)) (z : Config n)
    (a : Fin (n+2)) (hi : a ≠ i) (hr : a ≠ oneLeaves i (.inr r)) (y t y' t' : R3) :
    pos (joinTwo i r z y t) a = pos (joinTwo i r z y' t') a := by
  obtain ⟨k, rfl⟩ := exists_oneLeaves_inr hi
  have hk : k ≠ r := fun h => hr (by rw [h])
  obtain ⟨l, hl⟩ := exists_oneLeaves_inr hk
  rw [← hl]
  simp only [joinTwo, sectorSlotJoin, Division.pos_join_inr]

private lemma replace_joinTwo (i : Fin (n+2)) (r : Fin (n+1)) (z : Config n) (y t w : R3) :
    replacePos (joinTwo i r z y t) (oneLeaves i (.inr r)) w = joinTwo i r z y w := by
  apply ext_pos
  intro a
  rw [pos_replacePos]
  by_cases hr : a = oneLeaves i (.inr r)
  · subst a
    rw [ite_eq_left rfl, pos_second]
  rw [ite_eq_right hr]
  by_cases hi : a = i
  · subst a
    simp [joinTwo]
  exact pos_other i r z a hi hr _ _ _ _


private lemma commute {f : Config (n+2) → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hf : MemLp f 2 volume)
    (i : Fin (n+2)) (r : Fin (n+1)) :
    sliceOverlap u i (rankOneSlot v (oneLeaves i (.inr r)) f) =ᵐ[volume]
      rankOneSlot v r (sliceOverlap u i f) := by
  let j := oneLeaves i (.inr r)
  let g (z : Config n) (p : R3 × R3) := f (joinTwo i r z p.1 p.2)
  have hm : MemLp (fun p : Config n × R3 × R3 => g p.1 p.2)
      2 (volume.prod (volume.prod volume)) := hf.comp_measurePreserving (joinTwo_preserving i r)
  have huv : MemLp (fun p : R3 × R3 => u p.1 * v p.2) 2 (volume.prod volume) := by
    erw [memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable.comp_fst.mul
      hv.aestronglyMeasurable.comp_snd)]
    simp only [Pi.mul_apply, norm_mul, mul_pow]
    exact (hu.integrable_norm_pow two_ne_zero).mul_prod (hv.integrable_norm_pow two_ne_zero)
  have h0 : ∀ᵐ z, ∀ t, sliceOverlap u i (rankOneSlot v j f) (sectorSlotJoin r (t,z)) =
      rankOneSlot v r (sliceOverlap u i f) (sectorSlotJoin r (t,z)) := by
    filter_upwards [(hm.integrable_norm_pow two_ne_zero).prod_right_ae,
      hm.aestronglyMeasurable.prodMk_left] with z h1 h2 t
    have hg : MemLp (g z) 2 (volume.prod volume) :=
      (memLp_two_iff_integrable_sq_norm h2).2 h1
    have hb : Integrable (fun p => g z p * conj (u p.1 * v p.2)) (volume.prod volume) :=
      hg.integrable_mul huv.star
    have hs := integral_integral_swap (f := fun y w => g z (y,w) * conj (u y * v w)) hb
    rw [rankOneSlot_join]
    change (∫ y, inner ℂ (u y) (rankOneSlot v j f (joinTwo i r z y t))) = _
    simp only [rankOneSlot, j, pos_second, replace_joinTwo, RCLike.inner_apply]
    refine Eq.trans ?_ ((congrArg (fun a => v t * a) hs).trans ?_)
    · rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [g,map_mul]
      simp only [← integral_mul_const,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    · simp only [sliceOverlap, RCLike.inner_apply,g,joinTwo,map_mul,← integral_mul_const]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
  have h1 : ∀ᵐ p : R3 × Config n, sliceOverlap u i (rankOneSlot v j f)
      (sectorSlotJoin r p) = rankOneSlot v r (sliceOverlap u i f) (sectorSlotJoin r p) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with p hp
    exact hp _
  have h2 := ((sectorSlotJoin_embedding r).ae_map_iff (μ := volume)
    (p := fun z => sliceOverlap u i (rankOneSlot v j f) z =
      rankOneSlot v r (sliceOverlap u i f) z)).mpr h1
  rw [(measurePreserving_sectorSlotJoin r).map_eq] at h2
  exact h2

private lemma slot_norm {f : Config (n+1) → ℂ}
    (j : Fin (n+1)) :
    (∫ x, ‖rankOneSlot u j f x‖ ^ 2) = (∫ y, ‖u y‖ ^ 2) * ∫ z, ‖sliceOverlap u j f z‖ ^ 2 := by
  have hm : MeasurePreserving (sectorSlotJoin j) (volume.prod volume) volume :=
    measurePreserving_sectorSlotJoin j
  rw [← hm.integral_comp (sectorSlotJoin_embedding j)]
  have h (p : R3 × Config n) : rankOneSlot u j f (sectorSlotJoin j p) =
      u p.1 * sliceOverlap u j f p.2 := rankOneSlot_join u j f p.1 p.2
  simp only [h, norm_mul, mul_pow]
  exact integral_prod_mul (fun y => ‖u y‖ ^ 2) (fun z => ‖sliceOverlap u j f z‖ ^ 2)

def loss (u : R3 → ℂ) (i : Fin n) (f : Config n → ℂ) :=
  ∫ x, ‖f x - rankOneSlot u i f x‖ ^ 2

private lemma mass {f : Config n → ℂ} (hf : MemLp f 2 volume) :
    (∫ x, ‖f x‖^2) = ‖hf.toLp f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_eq_integral_of_ae hf.coeFn_toLp hf.coeFn_toLp]
  simp only [real_inner_self_eq_norm_sq]

lemma loss_eq {f : Config (n+1) → ℂ} (hu : MemLp u 2 volume) (hn : (∫ y, ‖u y‖^2) = 1)
    (hf : MemLp f 2 volume) (i : Fin (n+1)) :
    loss u i f = (∫ x, ‖f x‖^2) - ∫ z, ‖sliceOverlap u i f z‖^2 := by
  let p := rankOneSlot u i f
  have hp := memLp_rankOneSlot hu hf i
  let F := hf.toLp f
  let P := hp.toLp p
  have h : F - P =ᵐ[volume] (fun x => f x - p x) := by
    filter_upwards [Lp.coeFn_sub F P,hf.coeFn_toLp,hp.coeFn_toLp] with x hx hy hz
    rw [hx, Pi.sub_apply, show F x = f x from hy,show P x = p x from hz]
  have h0 : loss u i f = ‖F-P‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_eq_integral_of_ae h h]
    simp only [real_inner_self_eq_norm_sq]; rfl
  have he : ⟪F,P⟫_ℂ = Complex.ofReal (∫ z, ‖sliceOverlap u i f z‖^2) :=
    (inner_eq_integral_of_ae hf.coeFn_toLp hp.coeFn_toLp).trans (rankOneSlot_eq_sliceOverlap hu hf i)
  have h1 : ‖P‖ ^ 2 = (∫ z, ‖sliceOverlap u i f z‖^2) := by
    unfold P p
    rw [← mass hp,slot_norm i,hn,one_mul]
  rw [h0,norm_sub_sq (𝕜 := ℂ), he,h1,mass hf]
  simp only [RCLike.re_to_complex,Complex.ofReal_re,F]
  ring

lemma loss_contraction {f : Config (n+1) → ℂ} (hu : MemLp u 2 volume)
    (hn : (∫ y, ‖u y‖^2) = 1) (hv : MemLp v 2 volume) (hf : MemLp f 2 volume)
    (i : Fin (n+1)) (r : Fin n) :
    loss v r (sliceOverlap u i f) ≤ loss v (oneLeaves i (.inr r)) f := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ n =>
    let j := oneLeaves i (.inr r)
    let p := rankOneSlot v j f
    have hp := memLp_rankOneSlot hv hf j
    have hb := integral_sliceOverlap_sq_le hu (hf.sub hp) i
    rw [hn,one_mul] at hb
    refine le_trans (le_of_eq ?_) hb
    refine integral_congr_ae ?_
    filter_upwards [commute hu hv hf i r, ae_memLp_slice hf i,ae_memLp_slice hp i] with z hz h₁ h₂
    change ‖sliceOverlap u i f z - rankOneSlot v r (sliceOverlap u i f) z‖^2 =
      ‖sliceOverlap u i (f-p) z‖^2
    rw [← hz]
    simp only [sliceOverlap, Pi.sub_apply,RCLike.inner_apply,sub_mul]
    erw [integral_sub (h₁.integrable_mul hu.star) (h₂.integrable_mul hu.star)]
    rfl

def cellProbe (b : Fin n → R3 → ℂ) (x : Config n) := ∏ i, b i (pos x i)

lemma cellProbe_mem {b : Fin n → R3 → ℂ} (hb : ∀ i, MemLp (b i) 2 volume) :
    MemLp (cellProbe b) 2 volume := memLp_pos_prod hb

lemma cellProbe_overlap {f : Config (n+1) → ℂ} {b : Fin (n+1) → R3 → ℂ}
    (hb : ∀ i, MemLp (b i) 2 volume) (hf : MemLp f 2 volume) (i : Fin (n+1)) :
    (∫ x, ⟪cellProbe b x,f x⟫_ℂ) =
    ∫ z, ⟪cellProbe (fun j => b (oneLeaves i (.inr j))) z,sliceOverlap (b i) i f z⟫_ℂ := by
  let c := fun j => b (oneLeaves i (.inr j))
  have he (y : R3) (z : Config n) :
      cellProbe b (sectorSlotJoin i (y,z)) = b i y * cellProbe c z := by
    unfold cellProbe
    rw [← Equiv.prod_comp (oneLeaves i),Fintype.prod_sum_type]
    simp only [oneLeaves_inl,Fintype.prod_unique,pos_sectorSlotJoin]
    simp only [c,sectorSlotJoin,Division.pos_join_inr]
  have hi : Integrable (fun x => ⟪cellProbe b x,f x⟫_ℂ) :=
    hf.integrable_mul (cellProbe_mem hb).star
  rw [← (measurePreserving_sectorSlotJoin i).integral_comp (sectorSlotJoin_embedding i)]
  erw [integral_prod_symm _ ((measurePreserving_sectorSlotJoin i).integrable_comp_of_integrable hi)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Function.comp_apply,he,RCLike.inner_apply,sliceOverlap,map_mul,← mul_assoc]
  rw [integral_mul_const]

/-- The distance to a product line is bounded by the sum of distances to
the individual slot subspaces. The sharp constant is one in every sector. -/
theorem product_projection_le {f : Config n → ℂ} {b : Fin n → R3 → ℂ}
    (hb : ∀ i, MemLp (b i) 2 volume) (hn : ∀ i, (∫ y, ‖b i y‖^2) = 1)
    (hf : MemLp f 2 volume) :
    (∫ x, ‖f x‖^2) - ‖∫ x, ⟪cellProbe b x,f x⟫_ℂ‖^2 ≤ ∑ i, loss (b i) i f := by
  induction n with
  | zero =>
    rw [volume_euclideanSpace_eq_dirac]
    simp [cellProbe,RCLike.inner_apply]
  | succ n ih =>
    let i := Fin.last n
    let c := fun j => b (oneLeaves i (.inr j))
    have hs : (∑ j, loss (b j) j f) =
        loss (b i) i f + ∑ j, loss (c j) (oneLeaves i (.inr j)) f := by
      simpa only [Fintype.sum_sum_type,Fintype.sum_unique,oneLeaves_inl] using
        ((oneLeaves i).sum_comp (fun j => loss (b j) j f)).symm
    have h := ih (b := c) (fun _ => hb _) (fun _ => hn _)
      (memLp_sliceOverlap (hb i) hf i)
    have h' := h.trans (Finset.sum_le_sum fun j _ =>
      loss_contraction (hb i) (hn i) (hb (oneLeaves i (.inr j))) hf i j)
    rw [hs,loss_eq (hb i) (hn i) hf,cellProbe_overlap hb hf i]
    unfold c at *
    linarith

end MolecularGround.Fractional.Trimer
