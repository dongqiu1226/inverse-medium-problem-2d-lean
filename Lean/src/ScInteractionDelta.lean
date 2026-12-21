import ScResolventColumns

/-!
Lemma 4.7, lines 1121–1135. Tensor products of conjugate
rows telescope in their true angle spaces. This retains
both mixed terms and handles the double difference exactly.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def rowControl (s : RowFamily) (C : ℝ) : Prop :=
  boundedRow s ∧ ∀ x, ‖s x‖ ≤ C

def onDisk (L : ℝ) (v : Signal) : Prop :=
  ∀ᵐ x : Plane, L < ‖x‖ → v x = 0

variable {r s w t : RowFamily} {v : Signal} {L C D : ℝ}

theorem row_sub (hs : boundedRow s) (hr : boundedRow r) : boundedRow (s-r) := by
  have h1 : MemLp s 2 volume :=
    (memLp_two_iff_integrable_sq_norm hs.1).mpr hs.2
  have h2 : MemLp r 2 volume :=
    (memLp_two_iff_integrable_sq_norm hr.1).mpr hr.2
  have hm := h1.sub h2
  exact ⟨hm.aestronglyMeasurable,
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm⟩

theorem control_sub (hs : rowControl s C) (hr : rowControl r D) :
    rowControl (s-r) (C+D) := by
  refine ⟨row_sub hs.1 hr.1,fun x ↦ ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hs.2 x) (hr.2 x))

theorem controlled_product (hr : rowControl r C) (hs : boundedRow s) (v : Signal) :
    Integrable (fun x : Plane ↦ v x • angularPair (r x) (s x)) := by
  have hc := (norm_nonneg _).trans (hr.2 0)
  have h := (multiply_size hr.1.1 hc (Eventually.of_forall hr.2) v).1
  have hi := (contraction_integrable h hs false).smul (((2*Real.pi:ℝ):ℂ)⁻¹)
  refine hi.congr ?_
  filter_upwards with x
  simp only [Pi.smul_apply,multiplyRow,weighted_tensor,angularPair]
  rw [smul_comm]
  rfl

theorem disk_interaction (hv : onDisk L v) (r s : RowFamily) :
    interaction r s v = interaction (diskRow L r) (diskRow L s) v := by
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  by_cases hb : ‖x‖ ≤ L
  · rw [disk_eval hb,disk_eval hb]
  rw [hx (lt_of_not_ge hb),zero_smul,zero_smul]

theorem interaction_change (hs : rowControl s C) (hr : rowControl r D)
    (ht : boundedRow t) (hw : boundedRow w) (v : Signal) :
    interaction s t v - interaction r w v =
      orderedInteraction false (s-r) t v + orderedInteraction true (t-w) r v := by
  change _ = interaction (s-r) t v + interaction r (t-w) v
  unfold interaction
  rw [← integral_sub (controlled_product hs ht v) (controlled_product hr hw v),
    ← integral_add (controlled_product (control_sub hs hr) ht v)
      (controlled_product hr (row_sub ht hw) v)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply,angularPair,← smul_sub,← smul_add,pair_difference]

theorem interaction_double (hs : rowControl s C) (hr : rowControl r D)
    (ht : boundedRow t) (hw : boundedRow w) (v : Signal) :
    interaction s t v - interaction r w v =
      interaction (s-r) t v + interaction s (t-w) v - interaction (s-r) (t-w) v := by
  rw [interaction_change hs hr ht hw]
  change interaction (s-r) t v + interaction r (t-w) v = _
  have h : interaction s (t-w) v - interaction r (t-w) v =
      interaction (s-r) (t-w) v := by
    have hb := row_sub ht hw
    have he := interaction_change hs hr hb hb v
    have hz (a : CircleL2) : angularPair a 0 = 0 :=
      norm_eq_zero.mp (by rw [angular_pair_norm]; simp)
    change _ = interaction (s-r) (t-w) v + interaction r ((t-w)-(t-w)) v at he
    simpa [interaction,hz] using he
  rw [← h]
  abel

#print axioms row_sub
#print axioms control_sub
#print axioms controlled_product
#print axioms disk_interaction
#print axioms interaction_change
#print axioms interaction_double

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
