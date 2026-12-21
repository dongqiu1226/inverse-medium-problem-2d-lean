import FinishB2Linear

/-! Compactness is taken only after constructing a left inverse at
each orbit. In particular no inverse bound is assumed at a grazing
or zero-length ray. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
open Helmholtz.Data (Medium energyError Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces.RayForms.OpticalPath (Path liftPhase)
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
local instance : NormedAddCommGroup Body := inferInstance
local instance : NormedSpace ℝ Body := inferInstance
local instance : NormedAddCommGroup Stream := inferInstance
local instance : NormedSpace ℝ Stream := inferInstance
local instance : NormedAddCommGroup Node := inferInstance
local instance : NormedSpace ℝ Node := inferInstance
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {R C : ℝ} {s : Survey} {«σ» : Stock R} {K : Set Node} {f : Floor}

theorem uniform_lower (hK : IsCompact K)
    (h : ∀ z ∈ K, ∃ G : Body →L[ℝ] Body, ∀ y, G (L f s z y) = y) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ y, ‖y‖ ≤ C * ‖L f s z y‖ := by
  by_contra! he
  choose Z hZ Y hY using fun i : ℕ => he (i:ℝ)
  obtain ⟨z,hz,φ,hφ,ht⟩ := hK.tendsto_subseq hZ
  obtain ⟨G,hG⟩ := h z hz
  let c := 1 + ‖G‖
  have hc : 0 < c := by unfold c; positivity
  have h₁ : Tendsto (fun i => L f s (Z (φ i))) atTop (𝓝 (L f s z)) :=
    ((L_smooth f s).continuous.tendsto z).comp ht
  have h₂ : Tendsto (fun i => (φ i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨i,hi,hi'⟩ := ((Metric.tendsto_nhds.mp h₁ (1/(2*c)) (by positivity)).and
    (h₂.eventually (eventually_ge_atTop (2*c)))).exists
  rw [dist_eq_norm,norm_sub_rev] at hi
  let y := Y (φ i)
  let F := L f s (Z (φ i))
  have hh : ‖y‖ ≤ c*‖L f s z y‖ := by
    calc
      _ = ‖G (L f s z y)‖ := by rw [hG]
      _ ≤ ‖G‖*‖L f s z y‖ := G.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold c; linarith) (norm_nonneg _)
  have hu : ‖L f s z y‖ ≤ 1/(2*c)*‖y‖ + ‖F y‖ := by
    calc
      _ = ‖(L f s z - F) y + F y‖ := by rw [ContinuousLinearMap.sub_apply,sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        (((L f s z - F).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _))) le_rfl)
  have hv : 2*c*‖F y‖ < ‖y‖ :=
    (mul_le_mul_of_nonneg_right hi' (norm_nonneg _)).trans_lt (hY _)
  have hb := hh.trans (mul_le_mul_of_nonneg_left hu hc.le)
  rw [mul_add,← mul_assoc,show c*(1/(2*c)) = 1/2 by field_simp] at hb
  linarith

structure Budget (f : Floor) (s : Survey) (C : ℝ) (z : Node) : Prop where
  one : 1 ≤ C
  inverse : ∀ h : Body, ‖h‖ ≤ C * ‖L f s z h‖
  size : ‖z.2‖ ≤ C
  cost : ‖T f s z‖ ≤ C
  L' : ‖fderiv ℝ (L f s) z‖ ≤ C
  T' : ‖fderiv ℝ (T f s) z‖ ≤ C

theorem uniform_budget (hK : IsCompact K)
    (h : ∀ z ∈ K, ∃ G : Body →L[ℝ] Body, ∀ y, G (L f s z y) = y) :
    ∃ C : ℝ, ∀ z ∈ K, Budget f s C z := by
  obtain ⟨A,hA⟩ := uniform_lower hK h
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := fun z : Node =>
      (z.2,T f s z,fderiv ℝ (L f s) z,fderiv ℝ (T f s) z))
    (show ContinuousOn (fun z : Node =>
      (z.2,T f s z,fderiv ℝ (L f s) z,fderiv ℝ (T f s) z)) K from
      (continuous_snd.prodMk ((T_smooth f s).continuous.prodMk
        (((L_smooth f s).continuous_fderiv (by norm_num)).prodMk
          ((T_smooth f s).continuous_fderiv (by norm_num))))).continuousOn)
  refine ⟨max 1 (max A B),?_⟩
  intro z hz
  have hh := (hB z hz).trans ((le_max_right A B).trans (le_max_right 1 _))
  change max ‖z.2‖ (max ‖T f s z‖ (max ‖fderiv ℝ (L f s) z‖ ‖fderiv ℝ (T f s) z‖)) ≤ _ at hh
  simp only [_root_.max_le_iff] at hh
  exact ⟨le_max_left _ _,fun y => (hA z hz y).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _)) (norm_nonneg _)),
    hh.1,hh.2.1,hh.2.2.1,hh.2.2.2⟩

namespace Stock
variable («σ» : Stock R) (s : Survey)

def pairSet := closedBall (0:Plane) s.b ×ˢ closedBall (0:Plane) s.b

def point (z : «σ».K × Joint) : Node :=
  (z.1.val,state «σ».floor s z.1.val («σ».active z.1).simple z.2)

def nodes := «σ».point s '' (univ ×ˢ pairSet s)

theorem open_pair (hr : s.b < R) {p : Joint} (hp : p ∈ pairSet s) :
    p ∈ Flow.openPairs R := ⟨closedBall_subset_ball hr hp.1,closedBall_subset_ball hr hp.2⟩

theorem points_continuous (hr : s.b < R) :
    ContinuousOn («σ».point s) (univ ×ˢ pairSet s) := by
  intro z hz
  let g : «σ».K × Joint → Model × Joint := fun q => (q.1.val,q.2)
  have hg : Continuous g := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hp := open_pair s hr hz.2
  obtain ⟨V,hV,h⟩ := local_velocity («σ».active z.1).agree («σ».active z.1).simple hp
  obtain ⟨W,hW,h'⟩ := local_joined («σ».active z.1).agree («σ».active z.1).simple hp
  have hv : ContinuousAt (fun q : «σ».K × Joint => vel («σ».med q.1) q.2) z := by
    apply (hV.continuousAt.comp (f := g) (hg.continuousAt (x:=z))).congr_of_eventuallyEq
    filter_upwards [(hg.tendsto z).eventually h] with q hq
    exact (hq _ («σ».active q.1).simple («σ».active q.1).agree).symm
  have hw : ContinuousAt (fun q : «σ».K × Joint => joined («σ».active q.1).simple q.2) z := by
    apply (hW.continuousAt.comp (f := g) (hg.continuousAt (x:=z))).congr_of_eventuallyEq
    filter_upwards [(hg.tendsto z).eventually h'] with q hq
    exact (hq _ («σ».active q.1).simple («σ».active q.1).agree).symm
  have hu : ContinuousAt (fun q : «σ».K × Joint => q.1.val) z :=
    (continuous_subtype_val.comp continuous_fst).continuousAt
  have hm := (density_smooth «σ».floor s).continuous.continuousAt.comp
    (hu.prodMk (hv.prodMk hw))
  exact (hu.prodMk (hv.prodMk (hw.prodMk hm))).continuousWithinAt

theorem compact_nodes (hr : s.b < R) : IsCompact («σ».nodes s) := by
  letI : CompactSpace «σ».K := isCompact_iff_compactSpace.mp «σ».compact
  exact (isCompact_univ.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image_of_continuousOn
    («σ».points_continuous s hr)

theorem constants (hr : s.b < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : «σ».K, ∀ z : EndsE, Budget «σ».floor s C
      («σ».point s (k,B s.b z)) := by
  have hh : ∀ z ∈ «σ».nodes s, ∃ G : Body →L[ℝ] Body, ∀ y, G (L «σ».floor s z y) = y := by
    rintro _ ⟨⟨k,p⟩,hp,rfl⟩
    exact inverse_left «σ».floor s («σ».active k).agree («σ».active k).simple (open_pair s hr hp.2)
  obtain ⟨C,hC⟩ := uniform_budget («σ».compact_nodes s hr) hh
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro k z
  have hb := s.hd.trans s.hb
  have h := hC («σ».point s (k,B s.b z)) ⟨(k,B s.b z),⟨mem_univ _,on_boundary hb _,on_boundary hb _⟩,rfl⟩
  rwa [max_eq_left h.one]
end Stock

#print axioms Stock.constants
end Helmholtz.Simple.Upper.HalfOrder.Variation.PencilLine
end
