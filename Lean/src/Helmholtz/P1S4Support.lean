import Helmholtz.P1S4Variation
import Helmholtz.P1S4Gap

/-! Lemma 4.2, C. Spatial support of the continuous kernel of
B A D†. The support property is deduced from cutoff quantization
on L², including the branch for a spatial multiplication operator. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Reference ContinuousLinearMap
open scoped InnerProduct
namespace Helmholtz.P1S4Mean

def Concentrated (B : Op) (p : Pair) (d : ℝ) : Prop :=
  ∀ f : State, ∀ᵐ x ∂volume, d < dist p.1 x → B f x = 0

theorem concentrate {b : Kernel} {B : ℝ → Op} (hb : Cutoff b B) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p d, Local b p d h → Concentrated (B h) p d := by
  have hz (h : ℝ) (p : Pair) (d : ℝ) (hl : Local b p d h) (x : Plane)
      (hx : d < dist p.1 x) (ξ : Plane) : b h (x,ξ) = 0 := by
    by_contra hn
    have hs := hl (x,ξ) (subset_tsupport _ hn)
    rw [Prod.dist_eq] at hs
    exact hx.not_ge (by rw [dist_comm]; exact (le_max_left _ _).trans hs)
  rcases hb.2.2 with h|h
  · filter_upwards [h.2] with k hk p d hl f
    filter_upwards [hk f] with x hx hx'
    rw [hx.2]
    simp only [hz _ _ _ hl x hx',mul_zero,zero_mul,integral_zero]
  · filter_upwards [h] with k hk p d hl f
    filter_upwards [hk.2 f] with x hx hx'
    rw [hx,hz _ _ _ hl x hx',zero_mul]

variable {p q : Pair} {d : ℝ} {B A D : Op} {W : Pair → ℂ}

theorem Concentrated.orthogonal (hc : Concentrated B p d)
    {x : Plane} {r : ℝ} (hx : r < dist p.1 x - d) (f : State) :
    inner ℂ (test x r) (B f) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [value x r,hc f] with u hu hu'
  change inner ℂ (test x r u) (B f u) = 0
  by_cases h : u ∈ closedBall x r
  · rw [hu' (by
      have he := mem_closedBall.mp h
      linarith only [dist_triangle p.1 u x,he,hx]),inner_zero_right]
  · rw [hu,indicator_of_notMem h,inner_zero_left]

theorem Concentrated.adjoint (hc : Concentrated B p d)
    {x : Plane} {r : ℝ} (hx : r < dist p.1 x - d) : (B†) (test x r) = 0 := by
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [adjoint_inner_left]
  exact hc.orthogonal hx _

theorem support (hc : Continuous W) (hW : Represents (B ∘L A ∘L D†) W)
    (hb : Concentrated B q d) (hd : Concentrated D p d)
    (x y : Plane) (hxy : W (x,y) ≠ 0) : dist q.1 x ≤ d ∧ dist p.1 y ≤ d := by
  constructor
  · by_contra! h
    apply (norm_pos_iff.mpr hxy).not_ge
    apply limit hc hW
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr h))] with r hr
    change ‖inner ℂ (test x r) (B (A ((D†) (test y r))))‖ ≤ 0 * (area r)^2
    rw [hb.orthogonal hr,norm_zero,zero_mul]
  · by_contra! h
    apply (norm_pos_iff.mpr hxy).not_ge
    apply limit hc hW
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr h))] with r hr
    change ‖inner ℂ (test x r) (B (A ((D†) (test y r))))‖ ≤ 0 * (area r)^2
    rw [hd.adjoint hr,map_zero,map_zero,inner_zero_right,norm_zero,zero_mul]

#print axioms concentrate
#print axioms Concentrated.orthogonal
#print axioms Concentrated.adjoint
#print axioms support
end Helmholtz.P1S4Mean
end
