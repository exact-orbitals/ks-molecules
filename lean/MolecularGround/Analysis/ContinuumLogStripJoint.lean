module
public import MolecularGround.Analysis.ContinuumAnnulusLogContinuation
public import MolecularGround.Analysis.ContinuumMomentPhysicalPairing
open Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Compatible scalar strip functions with continuous dependence on an
auxiliary parameter glue jointly continuously. No selection regularity is
needed: each chosen analytic extension agrees locally with a fixed strip. -/
theorem continuumLogStrip_joint {X : Type*} [TopologicalSpace X]
    (a b δ w M D : ℝ) (N : ℕ) (hM : 0≤M) (hD : 1≤D)
    (H : X→ℕ → ℂ → ℂ)
    (hA : ∀ x n, n≤N → AnalyticOnNhd ℂ (H x n) (continuumLogStrip a b ((n:ℝ)*δ) w) ∧
      ∀ z∈continuumLogStrip a b ((n:ℝ)*δ) w,‖H x n z‖≤M*D^(n+1))
    (hEq : ∀ x n,n+1≤N → EqOn (H x n) (H x (n+1))
      (continuumLogStrip a b ((n:ℝ)*δ) w∩continuumLogStrip a b (((n+1:ℕ):ℝ)*δ) w))
    (hC : ∀ n≤N, ContinuousOn (fun p : X × ℂ =>H p.1 n p.2)
      (univ×ˢcontinuumLogStrip a b ((n:ℝ)*δ) w)) :
    let U := ⋃ n : Fin (N+1),continuumLogStrip a b ((n.val:ℝ)*δ) w
    ∃ F : X → ℂ → ℂ,
      ContinuousOn (fun p : X × ℂ =>F p.1 p.2) (univ×ˢU) ∧
      (∀ x,AnalyticOnNhd ℂ (F x) U) ∧
      (∀ x n, n≤N → EqOn (F x) (H x n) (continuumLogStrip a b ((n:ℝ)*δ) w)) ∧
      ∀ x z,z∈U → ‖F x z‖≤M*D^(N+1) := by
  intro U
  choose F hFa hFe hFb using fun x=>continuumLogStrip_glue a b δ w M D N hM hD (H x) (hA x) (hEq x)
  refine ⟨F,?_,hFa,hFe,hFb⟩
  intro p hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp hp.2
  have hOpen : IsOpen (univ×ˢcontinuumLogStrip a b ((n.val:ℝ)*δ) w : Set (X × ℂ)) :=
    isOpen_univ.prod (continuumLogStrip_open _ _ _ _)
  have hmem : p∈(univ×ˢcontinuumLogStrip a b ((n.val:ℝ)*δ) w : Set (X × ℂ)) := ⟨mem_univ _,hn⟩
  have hNear : (fun q : X × ℂ =>F q.1 q.2)=ᶠ[𝓝 p] (fun q=>H q.1 n.val q.2) := by
    filter_upwards [hOpen.mem_nhds hmem] with q hq
    exact hFe q.1 _ (Nat.le_of_lt_succ n.isLt) hq.2
  have hc := (hC n.val (Nat.le_of_lt_succ n.isLt)).continuousAt (hOpen.mem_nhds hmem)
  exact (hc.congr hNear.symm).continuousWithinAt

theorem continuumLogRay_joint_continuous (φ : ℝ) :
    Continuous (fun p : ContinuumSphere × ℂ =>continuumLogRay (p.1:R3) φ p.2) := by
  unfold continuumLogRay
  fun_prop

theorem continuumLogStrip_functions_joint
    (lo hi ε c δ M D a b : ℝ) (N : ℕ)
    (hlo : 0<lo) (hhi : 0<hi) (hε : 0<ε) (hε16 : ε≤1/16)
    (hc : 0<c) (hc16 : c≤1/16) (hstep : 8*|δ|<c*ε) (hab : a<b)
    (hM : 0≤M) (hD : 1≤D)
    (hFinal : continuumAnnulus (Real.exp a) (Real.exp b)⊆continuumAnnulusAt lo hi ε (N+1))
    (u : ℕ→R3→ℂ) (G : ℕ → ContinuumComplexR3→ℂ)
    (hU : ∀ n,ContinuousOn (u n) (continuumAnnulusAt lo hi ε n))
    (hLinks : ∀ n,ContinuumAnnulusLink (continuumAnnulusAt lo hi ε (n+1)) (fun y=>ε*‖y‖)
      c δ (M*D^(n+1)) (u n) (u (n+1)) (G n)) :
    let U := ⋃ n : Fin (N+1),continuumLogStrip a b ((n.val:ℝ)*δ) (c*ε/4)
    ∃ F : ContinuumSphere → ℂ → ℂ,
      ContinuousOn (fun p : ContinuumSphere × ℂ =>F p.1 p.2) (univ×ˢU) ∧
      (∀ ω,AnalyticOnNhd ℂ (F ω) U) ∧
      (∀ ω n,n≤N → EqOn (F ω) (fun z=>G n (continuumLogRay (ω:R3) ((n:ℝ)*δ) z))
        (continuumLogStrip a b ((n:ℝ)*δ) (c*ε/4))) ∧
      ∀ ω z,z∈U → ‖F ω z‖≤M*D^(N+1) := by
  intro U
  let H := fun (ω : ContinuumSphere) n z=>G n (continuumLogRay (ω:R3) ((n:ℝ)*δ) z)
  have hω (ω : ContinuumSphere) : ‖(ω:R3)‖=1 := by simpa [mem_sphere,dist_zero_right] using ω.property
  have hFun (ω : ContinuumSphere) := continuumLogStrip_functions lo hi ε c δ M D a b N hlo hhi hε hε16 hc hc16 hstep hab
    hFinal u G hU hLinks (ω:R3) (hω ω)
  apply continuumLogStrip_joint a b δ (c*ε/4) M D N hM hD H
    (fun ω n hn=>(hFun ω).1 n hn) (fun ω n hn=>(hFun ω).2 n hn)
  intro n hn p hp
  have h := continuumLogRay_ball (p.1:R3) (hω p.1) c ε hc hc16 hε hε16 a b ((n:ℝ)*δ) p.2 hp.2
  have hy : Real.exp p.2.re • (p.1:R3)∈continuumAnnulusAt lo hi ε (n+1) :=
    (continuumAnnulusAt_subset lo hi ε hlo hhi hε (Nat.succ_le_succ hn)) (hFinal h.1)
  have hG := (hLinks n).analytic _ (mem_iUnion.2 ⟨⟨_,hy⟩,h.2⟩)
  have hRay : ContinuousAt (fun q : ContinuumSphere × ℂ =>continuumLogRay (q.1:R3) ((n:ℝ)*δ) q.2) p :=
    (continuumLogRay_joint_continuous ((n:ℝ)*δ)).continuousAt
  have hG' : ContinuousAt (G n) (continuumLogRay (p.1:R3) ((n:ℝ)*δ) p.2) := hG.continuousAt
  have hComp : ContinuousAt (fun q : ContinuumSphere × ℂ => G n (continuumLogRay (q.1:R3) ((n:ℝ)*δ) q.2)) p := by
    unfold ContinuousAt at hG' hRay ⊢
    exact hG'.comp hRay
  exact hComp.continuousWithinAt

end MolecularGround
