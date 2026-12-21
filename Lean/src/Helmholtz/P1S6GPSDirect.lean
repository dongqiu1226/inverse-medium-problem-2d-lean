import Helmholtz.P1S6WignerKinetic
import Helmholtz.P1S6GPSBound
import Helmholtz.P1S6GPSProfile
import Helmholtz.P1S6Medium

/-! Lemma 6.3, lines 2513–2555. Class C. The direct exterior problem is used only for a single right hand side in the classical monotone class. Uniformity over all oscillatory amplitudes follows separately. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
variable {t : ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ}

variable {F : DiskOp}

def GPSDirect (t : ℝ) (F : DiskOp) :=
  ∀ v : ℂ → ℝ, ∀ hv : GPSProfile v,
    let V := pointwise area (positionValue v hv.smooth)
    (∀ f, ∃ y, y = F (f + V y)) ∧ SourceBound t F V

theorem GPSDirect.free (h : GPSDirect t F) (ht : 0 < t) (ht' : t ≤ 1) :
    ‖F‖ ≤ 93*t⁻¹ := by
  have he : pointwise area (positionValue (fun _ => 0) gps_empty.smooth) = 0 := by
    apply ContinuousLinearMap.ext
    refine congrFun (disk_dense.equalizer (by fun_prop) (by fun_prop) ?_)
    funext f
    have hz : positionValue (fun _ => 0) gps_empty.smooth = 0 := by
      ext y
      change ((0:ℝ):ℂ) = 0
      exact Complex.ofReal_zero
    simp [Function.comp_apply,pointwise_embed,hz]
  have hh := (h _ gps_empty).2
  rw [he] at hh
  apply opNorm_le_bound _ (by positivity)
  intro f
  exact hh.estimate ht ht' (f:=f) (by simp)

variable (M : Model ℂ) (N u : ℝ)

def physicalV : DiskOp := baseOp area coordinates M + u • waveOp area coordinates M N

theorem medium_value (hv : GPSProfile (M.profileV N u)) :
    pointwise area (positionValue (M.profileV N u) hv.smooth) = physicalV M N u := by
  apply ContinuousLinearMap.ext
  intro f
  rw [physicalV,add_apply,smul_apply]
  apply Lp.ext
  unfold baseOp waveOp
  filter_upwards [pointwise_ae area (positionValue (M.profileV N u) hv.smooth) f,
    Lp.coeFn_add (pointwise area (baseValue coordinates M) f)
      (u • pointwise area (waveValue coordinates M N) f),
    pointwise_ae area (baseValue coordinates M) f,
    Lp.coeFn_smul u (pointwise area (waveValue coordinates M N) f),
    pointwise_ae area (waveValue coordinates M N) f] with y hy ha hr hu hq
  rw [hy,ha,Pi.add_apply,hr,hu,Pi.smul_apply,hq,Complex.real_smul]
  change ((↑(M.r (coordinates y) + u * M.Q N (coordinates y)) : ℂ) * f y) =
    (M.r (coordinates y):ℂ) * f y + (u:ℂ) * ((M.Q N (coordinates y):ℂ) * f y)
  push_cast
  ring

def opened (N : ℝ) : Set ℝ := {u | |u| < (3/2)*(N^3)⁻¹}

theorem opened_open : IsOpen (opened N) :=
  isOpen_lt continuous_abs continuous_const

theorem opened_mem (hN : 1 ≤ N) (hu : |u| ≤ (N^3)⁻¹) : u ∈ opened N := by
  have h : 0 < N := zero_lt_one.trans_le hN
  show |u| < (3/2)*(N^3)⁻¹
  linarith [show 0 < (N^3)⁻¹ by positivity]

theorem physical_volume (h : GPSDirect t F) (ht : 0 < t) (ht' : t ≤ 1)
    (hv : GPSProfile (M.profileV N u)) :
    (∀ f, volumeInverse F (physicalV M N u) f = F
      (f + physicalV M N u (volumeInverse F (physicalV M N u) f))) ∧
    (∀ y, y = F (physicalV M N u y) → y = 0) ∧
    ‖volumeInverse F (physicalV M N u)‖ ≤ 93*t⁻¹ := by
  obtain ⟨hs,hb⟩ := h _ hv
  rw [medium_value M N u hv] at hs hb
  obtain ⟨he,hn⟩ := volume_spec hb ht ht' hs
  exact ⟨he,hb.unique ht ht',hn⟩

#print axioms GPSDirect
#print axioms GPSDirect.free
#print axioms medium_value
#print axioms opened_open
#print axioms opened_mem
#print axioms physical_volume
end Helmholtz.Instability.P1HS

