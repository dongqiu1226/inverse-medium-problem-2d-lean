import NextA1RaySample

/-! Fourier screens are put on the physical endpoints of the box.
The constants are uniform over the entire bounded time region. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set Filter Topology MeasureTheory Metric
open Helmholtz.P1Path Helmholtz.P1S4Actual Helmholtz.P1S4Moving
open Helmholtz.P1S4Reference Helmholtz.P1S4RawProp Helmholtz.P1S4Mask
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (Motion)
open scoped Real

variable {m n : ℝ → Plane → ℝ} {Z : Set Phase} {r T h U G : ℝ}
variable (K : Triplet m n Z r)

namespace Triplet

def region : Set Plane := ⋃ i, closedBall (K.ends i).1 r

theorem region_compact : IsCompact K.region :=
  isCompact_iUnion fun i => isCompact_closedBall _ _

theorem region_mem (i : Fin 6) (x : Plane) (hx : dist (K.ends i).1 x ≤ r) :
    x ∈ K.region :=
  mem_iUnion.mpr ⟨i,mem_closedBall.mpr (by rwa [dist_comm])⟩

structure Screen (hr : 0 < r) (T h U G : ℝ) : Prop where
  scale : 1 ≤ U
  volume : volume.real K.region ≤ U
  a : Gate h (2*r) r U G K.first.stop (mask (screen hr K.first.stop) h)
  b : Gate h (2*r) r U G K.second.start (mask (screen hr K.second.start) h)
  e : Gate h (2*r) r U G K.second.stop (mask (screen hr K.second.stop) h)
  c : Gate h (2*r) r U G K.third.stop (mask (screen hr K.third.stop) h)
  left : ∀ t, |t| ≤ T → K.first.Sample K.region h t U G
  center : ∀ t, |t| ≤ T → K.second.Sample K.region h t U G
  right : ∀ t, |t| ≤ T → K.third.Sample K.region h t U G

theorem screens (cal : Calculus) (M : Motion m) (N : Motion n)
    (hT : 0 ≤ T) (hr : 0 < r) : Ready (K.Screen hr T) := by
  have hscale : Ready (fun _ U _ => 1 ≤ U ∧ volume.real K.region ≤ U) := by
    let A := max 1 (volume.real K.region)
    have ha : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨A,ha,fun _ => ⟨1,zero_lt_one,?_⟩⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with h hh h₀ U G hu _
    have hh' : 0 < h := hh
    apply max_le_iff.mp
    exact (le_mul_of_one_le_right ha.le ((one_le_inv₀ (by positivity)).mpr
      (pow_le_one₀ hh'.le (show h < 1 from h₀).le))).trans hu
  have h₁ := K.first.samples cal M hT hr (Ω:=K.region) (fun x hx =>
    hx.elim (K.region_mem 0 x) (K.region_mem 1 x))
  have h₂ := K.second.samples cal M hT hr (Ω:=K.region) (fun x hx =>
    hx.elim (K.region_mem 2 x) (K.region_mem 3 x))
  have h₃ := K.third.samples cal N hT hr (Ω:=K.region) (fun x hx =>
    hx.elim (K.region_mem 4 x) (K.region_mem 5 x))
  have maskReady (p : Phase) :=
    P1S4RawProp.cutoff (p:=p) (screen hr p) hr (screen_support hr p)
  have masks := (maskReady K.first.stop).and ((maskReady K.second.start).and
    ((maskReady K.second.stop).and (maskReady K.third.stop)))
  refine (hscale.and (masks.and (h₁.and (h₂.and h₃)))).mono ?_
  rintro h U G ⟨⟨hu,ho⟩,⟨ha,hb,he,hc⟩,hl,hj,hn⟩
  exact ⟨hu,ho,ha,hb,he,hc,hl,hj,hn⟩

end Triplet
end Helmholtz.Nontrapping.ShellGain.Early
end
