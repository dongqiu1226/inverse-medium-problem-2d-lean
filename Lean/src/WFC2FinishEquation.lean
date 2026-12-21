import WFC2FinishLift
import CnIntrinsic

/-! §6.3. An L² solution of the disk integral equation gives a
radiating solution on the whole plane. The contrast source is
subtracted in the weak equation, before applying any estimate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.Source
open P1Flow
open Helmholtz.Nontrapping (chart)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Direct.Comparison (freeField freeKernel zeroTest)
open Helmholtz.WaveWindow.Control (shift_equation shifted)
open Helmholtz.Paper.SmoothRows (rawForced)
open Helmholtz.Concentration.LocalResolvent (radiates)
local notation "Pt" => Helmholtz.Data.Plane
set_option maxHeartbeats 1850000

variable {H : Radial.Profile} {B : ℂ → ℂ} {k : ℝ} {n : ℂ → ℝ} {u f : Waves area}

theorem source_rows (hs : SameHankel B H) (hk : 0 < k) (x : Disk) (q : Waves area) :
    freeField H k (weightedSource k q) (chart.symm (coordinates x)) =
      ∫ y, radial coordinates k⁻¹ B x y * q y ∂area := by
  unfold freeField
  rw [disk_integral_plane _ (fun z hz => by simp [weightedSource,extend_plane_zero q hz])]
  apply integral_congr_ae
  have hne : ∀ᵐ z ∂Measure.map coordinates area, z ≠ coordinates x := by
    rw [coord_area]
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  rw [coord_embed.measurableEmbedding.ae_map_iff] at hne
  filter_upwards [hne] with y hy
  have h := row_eq hs hk x (chart.symm (coordinates y)) (fun he => hy (chart.symm.injective he))
  rw [chart.apply_symm_apply] at h
  rw [weightedSource,extend_plane_val,← mul_assoc,← h]
  rfl

theorem volume_source (hn : Continuous n) (f u : Waves area) :
    ∃ q : Waves area, (q : Disk → ℂ) =ᵐ[area]
      fun y => f y + ((n (coordinates y)-1 : ℝ) : ℂ)*u y := by
  let b : C(Disk,ℂ) := ⟨fun y => ((n (coordinates y)-1 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((hn.comp coordinates.continuous).sub continuous_const)⟩
  refine ⟨f + pointwise area b u,?_⟩
  filter_upwards [Lp.coeFn_add f (pointwise area b u),pointwise_ae area b u] with y hy hy'
  rw [hy,Pi.add_apply,hy']
  rfl

theorem source_plane (c : ClassicalFacts H) (hs : SameHankel B H) (hk : 0 < k)
    (hn : Continuous n) (he : ∀ z, 4 ≤ ‖z‖ → n z = 1)
    (hu : (u : Disk → ℂ) =ᵐ[area] (fun x =>
      ∫ y, radial coordinates k⁻¹ B x y *
        (f y + ((n (coordinates y)-1 : ℝ) : ℂ)*u y) ∂area)) :
    ∃ w : Pt → ℂ, Continuous w ∧ radiates (1/k) w ∧
      rawForced k (n ∘ chart) w (weightedSource k f) ∧
      ∀ᵐ x : Pt, ‖x‖ ≤ 4 → w x = extendPlane u x := by
  obtain ⟨q,hq⟩ := volume_source hn f u
  let w := freeField H k (weightedSource k q)
  have ht : HasCompactSupport (weightedSource k q) :=
    (isCompact_closedBall (0:Pt) 4).of_isClosed_subset (isClosed_tsupport _)
      (weighted_support k q)
  obtain ⟨hw,hp,hr⟩ := c.green k hk _ (weighted_mem k q) ht
  have hwu : ∀ᵐ x : Pt, ‖x‖ ≤ 4 → w x = extendPlane u x := by
    apply lift_ae_disk
    filter_upwards [hu] with x hx
    change w (chart.symm (coordinates x)) = _
    rw [extend_plane_val,hx,show w _ = _ from source_rows hs hk x q]
    apply integral_congr_ae
    filter_upwards [hq] with y hy
    rw [hy]
  have hq' : ∀ᵐ x : Pt, ‖x‖ ≤ 4 → extendPlane q x =
      extendPlane f x + ((n (chart x)-1:ℝ):ℂ)*extendPlane u x := by
    apply lift_ae_disk
    filter_upwards [hq] with y hy
    simp only [extend_plane_val,chart.apply_symm_apply]
    exact hy
  have hz : shifted 1 (n ∘ chart) w (weightedSource k q) k =ᵐ[volume] weightedSource k f := by
    filter_upwards [hq',hwu] with x hx hx'
    rw [shifted,weightedSource,weightedSource,Function.comp_apply,Pi.one_apply,Complex.ofReal_one]
    by_cases h : ‖x‖ ≤ 4
    · rw [hx h,hx' h,Complex.ofReal_sub,Complex.ofReal_one]
      ring
    have hh := lt_of_not_ge h
    rw [extend_plane_zero q hh,extend_plane_zero f hh,he _ (by rw [chart.norm_map]; exact hh.le)]
    simp
  refine ⟨w,hw,hr,?_,hwu⟩
  intro φ hφ hc
  apply zeroTest.change ((shift_equation hp (n ∘ chart)) φ hφ hc)
  filter_upwards [hz] with x hx
  change w x * _ - shifted 1 (n ∘ chart) w (weightedSource k q) k x * φ x = _
  rw [hx]

#print axioms source_plane
end Helmholtz.Instability.P1HS.Cone.Source
end
