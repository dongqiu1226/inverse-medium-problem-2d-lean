import HourDisk

/- The single-frequency source inequality is used only on solutions.
   Solvability of the disk equation for arbitrary L² sources is deduced
   below by the compact-operator alternative, not assumed. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real ContDiff
open Helmholtz.HourD
namespace Helmholtz.Instability.P1HS.Cone.Source
open P1Flow P1Flow.Model

def Acts (B : ℂ → ℂ) (t : ℝ) (F : DiskOp) : Prop :=
  ∀ f : Waves area, (F f : Disk → ℂ) =ᵐ[area]
    fun x => ∫ y, radial coordinates t B x y * f y ∂area

/-- Graham–Pembery–Spence (1.9)–(1.10), free-space volume formulation
    in d=2 with A=Id, μ₁=1. Sources vanish outside radius four. The
    larger radius R is used only in the a priori bound. -/
def MonotoneSourceEstimate (B : ℂ → ℂ) : Prop :=
  ∀ t μ R : ℝ, 0 < t → t ≤ 1 → 0 < μ → 4 < R →
    ∀ n : ℂ → ℝ, ContDiff ℝ ∞ n → (∀ z, 0 < n z) →
      (∀ z, 4 ≤ ‖z‖ → n z = 1) → (∀ z, μ ≤ n z + fderiv ℝ n z z) →
      ∀ f u : Waves area, (u : Disk → ℂ) =ᵐ[area] (fun x =>
        ∫ y, radial coordinates t B x y *
          (f y + ((n (coordinates y)-1 : ℝ) : ℂ)*u y) ∂area) →
        μ*t^2*‖u‖^2 ≤ 4*(R^2+μ⁻¹*(R+t/2)^2)*‖f‖^2

variable {k t : ℝ} {H : Radial.Profile} {B : ℂ → ℂ} {F V : DiskOp}

theorem Acts.rep (h : Acts B t F) : Represents area F (radial coordinates t B) := by
  intro f
  filter_upwards [h (embed area f)] with x hx
  rw [hx]
  apply integral_congr_ae
  filter_upwards [embed_ae area f] with y hy
  rw [hy]

theorem construct (hs : CompactKernel) (c : ClassicalFacts H) (hk : 0 < k)
    (hb : SameHankel B H) :
    ∃ T : DiskOp, IsCompactOperator T ∧ Acts B k⁻¹ T := by
  obtain ⟨T,hT,he⟩ := hs Disk area (diskKernel H k) (disk_square c hk)
  refine ⟨T,hT,?_⟩
  intro f
  filter_upwards [he f] with x hx
  rw [hx]
  apply integral_congr_ae
  filter_upwards [disk_row hb hk x] with y hy
  rw [hy]

theorem bound (gps : MonotoneSourceEstimate B) (ht : 0 < t) (ht' : t ≤ 1)
    (ha : Acts B t F) {v : ℂ → ℝ} (hv : GPSProfile v) :
    SourceBound t F (pointwise area (positionValue v hv.smooth)) := by
  let n := fun z => 1 + v z
  have hn : ContDiff ℝ ∞ n := contDiff_const.add hv.smooth
  have hp (z : ℂ) : 0 < n z := (by norm_num : (0:ℝ) < 1/2).trans_le (hv.range z).1
  have he (z : ℂ) (hz : 4 ≤ ‖z‖) : n z = 1 := by
    unfold n
    rw [hv.outside z (by linarith),add_zero]
  have hr (z : ℂ) : 1/8 ≤ n z + fderiv ℝ n z z := by
    have h : fderiv ℝ n z = fderiv ℝ v z :=
      ((hv.smooth.differentiable (by simp) z).hasFDerivAt.const_add 1).fderiv
    rw [h]
    exact hv.radial z
  intro f u hu
  have sol : (u : Disk → ℂ) =ᵐ[area] (fun x =>
      ∫ y, radial coordinates t B x y *
        (f y + ((n (coordinates y)-1 : ℝ) : ℂ)*u y) ∂area) := by
    let W := pointwise area (positionValue v hv.smooth)
    have hu' : (u : Disk → ℂ) =ᵐ[area] (F (f+W u) : Disk → ℂ) :=
      EventuallyEq.of_eq (congrArg (fun w : Waves area => (w : Disk → ℂ)) hu)
    refine hu'.trans ((ha (f+W u)).trans ?_)
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f (W u),pointwise_ae area (positionValue v hv.smooth) u]
      with y hy hy'
    change W u y = _ at hy'
    rw [hy,Pi.add_apply,hy']
    simp [n,positionValue]
  have h := gps t (1/8) 5 ht ht' (by norm_num) (by norm_num) n hn hp he hr f u sol
  rw [show ((1:ℝ)/8)⁻¹ = 8 by norm_num] at h
  norm_num at h ⊢
  exact h

theorem solve (hc : IsCompactOperator F) (ht : 0 < t) (ht' : t ≤ 1)
    (hb : SourceBound t F V) (f : Waves area) : ∃ y, y = F (f + V y) := by
  have h : IsCompactOperator (V*F) := hc.clm_comp V
  rcases h.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℂ) ≠ 0) with he|hr
  · obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    have e : V (F v) = (1:ℂ) • v := hv.apply_eq_smul
    rw [one_smul] at e
    have hz := hb.unique ht ht' (F v) (congrArg F e.symm)
    rw [hz,map_zero] at e
    exact (hv.2 e.symm).elim
  rw [spectrum.mem_resolventSet_iff,map_one] at hr
  obtain ⟨J,hJ,_⟩ := isUnit_iff_exists.mp hr
  have hsol : J f - V (F (J f)) = f := DFunLike.congr_fun hJ f
  exact ⟨F (J f),congrArg F (sub_eq_iff_eq_add.mp hsol)⟩

theorem direct (gps : MonotoneSourceEstimate B) (ht : 0 < t) (ht' : t ≤ 1)
    (hc : IsCompactOperator F) (ha : Acts B t F) : GPSDirect t F := by
  intro v hv
  have h := bound gps ht ht' ha hv
  exact ⟨solve hc ht ht' h,h⟩

theorem family (hs : CompactKernel) (c : ClassicalFacts H) (hb : SameHankel B H)
    (gps : MonotoneSourceEstimate B) :
    ∃ F : ℝ → DiskOp, ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k) := by
  classical
  have aux (k : ℝ) : ∃ T : DiskOp, 1 ≤ k →
      Represents area T (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ T := by
    by_cases hk : 1 ≤ k
    · have hp := zero_lt_one.trans_le hk
      obtain ⟨T,hc,ha⟩ := construct hs c hp hb
      exact ⟨T,fun _ => ⟨ha.rep,direct gps (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hk) hc ha⟩⟩
    exact ⟨0,fun h => (hk h).elim⟩
  choose F hF using aux
  exact ⟨F,hF⟩

end Helmholtz.Instability.P1HS.Cone.Source
end
