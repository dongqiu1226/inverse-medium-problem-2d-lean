import Helmholtz.P1S6GPSDirect
import Helmholtz.P1S6OutgoingFree

/-! Lemma 6.2, lines 2310–2332. Class C. Use the fundamental solution and the single-source estimate to derive the weak equation for the background volume resolvent. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


open TestSpace
variable (M : Model ℂ) {F : LocalOp} {t : ℝ} {B : ℂ → ℂ}

def R (F : LocalOp) := volumeInverse F (baseOp area coordinates M)

theorem background_eq (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : GPSDirect t F) :
    (∀ f, R M F f = F (f + baseOp area coordinates M (R M F f))) ∧ ‖R M F‖ ≤ 93*t⁻¹ := by
  obtain ⟨N,hn,h⟩ := M.profile_margin bg hb
  have hpos : 0 < N := by linarith
  obtain ⟨he,_,hp⟩ := physical_volume M N 0 hg ht ht'
    (h N le_rfl 0 (by rw [abs_zero]; positivity))
  simp only [physicalV,zero_smul,add_zero] at he hp
  exact ⟨he,hp⟩

theorem background_weak (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : GPSDirect t F)
    (hu : Fundamental B) (hf : Represents area F (radial coordinates t B)) (v : Waves area) :
    Weak insertTest (freeDifferential t) (baseOp area coordinates M) (R M F v) v := by
  have hi := disk_inverse hu ht (radial_integrable_full hu ht) hf
  have he := (background_eq M bg hb ht ht' hg).1 v
  intro f
  rw [differential,inner_sub_left,← adjoint_inner_right,self_base]
  have hu' : inner ℂ (freeDifferential t f) (R M F v) =
      inner ℂ (insertTest f) (v + baseOp area coordinates M (R M F v)) := by
    conv_lhs => rw [he,← adjoint_inner_left,(hi f).2]
  rw [hu',inner_add_right,add_sub_cancel_right]

theorem background_shade (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (f : Waves area) :
    sourceCut (baseOp area coordinates M f) = baseOp area coordinates M f := by
  simpa only [sourceCut,zero_smul,add_zero] using shade_preserves area coordinates M bg hb 1 0 f

theorem wave_shade (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (N : ℝ) (f : Waves area) :
    sourceCut (waveOp area coordinates M N f) = waveOp area coordinates M N f := by
  have h := shade_preserves area coordinates M bg hb N 1 f
  simp only [one_smul,add_apply,map_add] at h
  exact add_left_cancel (((congrArg (fun z => z + sourceCut (waveOp area coordinates M N f))
    (background_shade M bg hb f)).symm).trans h)


#print axioms R
#print axioms background_eq
#print axioms background_weak
#print axioms background_shade
#print axioms wave_shade
end Cone
end Helmholtz.Instability.P1HS

