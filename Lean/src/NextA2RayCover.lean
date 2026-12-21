import NextA1Triplet
import WFA3Pieces
import WFA3Expand

/-! Resolve all three kernels into spatial and momentum patches.
Only the shared observation end is constrained to be near z. In
particular the two ends of the central leg can meet ξ = 0. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open Set Filter Topology MeasureTheory
open Helmholtz.P1Path Helmholtz.Interfaces
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open Helmholtz.P1S4Moving Helmholtz.P1S4Profile Helmholtz.P1S4RawProp
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.WFA3 (pieces_exist physical_sum expand_term)
open Helmholtz.P1S4Integral (term)
open scoped Real ComplexConjugate

structure RayCover (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (E B : Symbol) (r : ℝ) where
  outSize : ℕ
  inSize : ℕ
  box : Fin outSize × Fin inSize → RayLeg m r
  active : ∀ i, (box i).start ∈ tsupport (Function.uncurry B)
  reconstruct : ∀ h, 0 < h → ∀ t p,
    physical m E B χ h t p = ∑ i, (box i).W h t p

variable {m n : ℝ → Plane → ℝ} {χ ϑ : ℝ → ℝ} {B E J K F : Symbol}
    {Z : Set Phase} {z : Phase} {r h : ℝ}

theorem ray_cover (m : ℝ → Plane → ℝ) (hE : Pure E) (hB : Pure B) (H : Profile χ)
    (hr : 0 < r) : Nonempty (RayCover m χ E B r) := by
  obtain ⟨P⟩ := pieces_exist hE hr
  obtain ⟨Q⟩ := pieces_exist hB hr
  let f : Fin P.size × Fin Q.size → RayLeg m r := fun i =>
    ⟨Q.center i.2,P.center i.1,P.part i.1,Q.part i.2,χ,
      P.pure i.1,Q.pure i.2,H,Q.close i.2,P.close i.1⟩
  exact ⟨⟨P.size,Q.size,f,fun i => Q.active i.2,
    fun _ hh t p => physical_sum hE hB P Q m χ hh t p⟩⟩

namespace RayCover
variable (D : RayCover m χ E B r) (L : RayCover m ϑ J K r) (N : RayCover n χ F B r)

abbrev Index (D : RayCover m χ E B r) := Fin D.outSize × Fin D.inSize

def triples (hz : z ∈ Z) (hb : near B z r) (i : N.Index × D.Index × L.Index) :
    Triplet m n Z r :=
  ⟨z,hz,D.box i.2.1,L.box i.2.2,N.box i.1,hb _ (D.active i.2.1),hb _ (N.active i.1)⟩

theorem side_eq (hh : 0 < h) (t : ℝ) (x : Plane) :
    side (physical m E B χ) h t x =
      fun y => ∑ i, side (D.box i).W h t x y := by
  funext y
  unfold side
  rw [D.reconstruct h hh,map_sum]

theorem hub_eq (hh : 0 < h) (t : ℝ) :
    hub (physical m E B χ) h t =
      fun x y => ∑ i, hub (D.box i).W h t x y := by
  funext x y
  unfold hub
  rw [D.reconstruct h hh,map_sum]

theorem expanded (hm : Smoothing m) (hn : Smoothing n)
    (hz : z ∈ Z) (hb : near B z r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (x : Plane) (t : Times) (q v : Plane → ℂ),
      Test q → Test v →
      term (side (physical m E B χ) h (-(t 0)) x) (side (physical n F B χ) h (-(t 2)) x)
        (hub (physical m J K ϑ) h (t 1)) q v =
        ∑ i, (triples D L N hz hb i).term h x t 1 q v := by
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr fun i => (D.box i).joint hm,
    eventually_all.mpr fun j => (L.box j).joint hm,
    eventually_all.mpr fun k => (N.box k).joint hn] with h hh hd hl hn x t q v hq hv
  have hp : 0 < h := hh
  rw [D.side_eq hp,N.side_eq hp,L.hub_eq hp,← one_mul (term _ _ _ _ _)]
  exact expand_term (L := fun i => side (D.box i).W h (-(t 0)) x)
    (K := fun j => hub (L.box j).W h (t 1))
    (N := fun k => side (N.box k).W h (-(t 2)) x)
    (fun i => (hd i).side_cont continuous_const continuous_const continuous_id)
    (fun j => (hl j).hub_cont continuous_const continuous_fst continuous_snd)
    (fun k => (hn k).side_cont continuous_const continuous_const continuous_id) hq hv 1

end RayCover
end Helmholtz.Nontrapping.ShellGain.Early
end
