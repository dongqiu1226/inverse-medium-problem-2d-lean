import HourFCorridor

/-! Exact backwards images of the observation cone, including the
momenta and the change of time from the Hamiltonian of the scattering
problem to the unit-sphere half-wave. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

variable {r p a b : ℕ} {δ : ℝ} {rev : Bool} {h : LensData r p}
    (lee : LeeFlow (Phase ℂ))

def Transit (M : Model ℂ) (lee : LeeFlow (Phase ℂ)) («λ₀» : ℝ) (D : Set ℂ)
    (x y : ℂ × ℂ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ opticalTime M lee «λ₀» x s = π ∧ M.frozen lee 1 0 s x = y ∧
    ∀ t ∈ Icc 0 s, (M.frozen lee 1 0 t x).1 ∈ D

abbrev reverseP (x : ℂ × ℂ) : ℂ × ℂ := (x.1,-x.2)

theorem horizontal_motion (m : Margin h δ) {s : ℝ} {x : ℂ × ℂ} (hs : 0 < s)
    (hzone : ∀ t ∈ Icc 0 s, plateau h ((medium h).frozen lee 1 0 t x).1) :
    ∀ t ∈ Icc 0 s,
      inner ℝ east ((medium h).frozen lee 1 0 t x).2 = inner ℝ east x.2 ∧
      inner ℝ east ((medium h).frozen lee 1 0 t x).1 =
        inner ℝ east x.1 + 2*inner ℝ east x.2*t := by
  let F := fun t => (medium h).frozen lee 1 0 t x
  let X := fun t => inner ℝ east (F t).1
  let P := fun t => inner ℝ east (F t).2
  have h₀ : F 0 = x := (medium h).frozen_init lee 1 0 x
  have hP (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt P 0 t := by
    have hh := (medium h).axis_mom lee east x t
    rw [m.chan.flat _ (hzone t ht)] at hh
    exact hh
  have he (t : ℝ) (ht : t ∈ Icc 0 s) : P t = P 0 := by
    have hn := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hP z hz).hasDerivWithinAt)
      (fun _ _ => show ‖(0:ℝ)‖ ≤ 0 by simp) (left_mem_Icc.mpr hs.le) ht
    rw [zero_mul] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  intro t ht
  have hx : X t-X 0 = 2*P 0*t := by
    rcases ht.1.eq_or_lt with heq|hlt
    · rw [← heq];ring
    exact Axis.displacement hlt (fun z => (medium h).axis_pos lee east x z)
      (fun z hz => he z ⟨hz.1,hz.2.trans ht.2⟩)
  have hp := he t ht
  unfold X P at hx
  unfold P at hp
  rw [h₀] at hp hx
  exact ⟨hp,(sub_eq_iff_eq_add'.mp hx)⟩

set_option maxHeartbeats 2000000 in
theorem forward_transit (m : Margin h δ) (hab : Hop rev a b) (ha : a < 2^r) (hb : b < 2^r)
    {x : ℂ × ℂ} (hz : x.1 ∈ port h a) (hc : (medium h).Char x)
    (hp : 1-4*δ ≤ orient rev * inner ℝ east x.2) :
    Transit (medium h) lee (frequency r) (corridor h (min a b)) x
      (shift r b a x.1,conj x.2) := by
  let M := medium h
  let F := fun t => M.frozen lee 1 0 t x
  have hpt := port_shift h hz b
  have h₁ := tube_plateau h (port_tube h ha hz)
  have h₂ := tube_plateau h (port_tube h hb hpt)
  have hdist : inner ℝ east (shift r b a x.1) =
      inner ℝ east x.1 + orient rev*π/frequency r := by
    rw [east_eq,east_eq,shift_re,jump,hab.distance r,mul_div_assoc]
  obtain ⟨s,hs,he,hz'⟩ := M.physical_turn lee m.chan (strip_chart h) (frequency_pos r)
    (orient_abs rev) hc h₁ hp (by rw [← hdist];exact h₂.1)
  have hend : F s = (shift r b a x.1,conj x.2) := by
    have hf := he
    change Antipodal east north (frequency r) (orient rev) x (F s) at hf
    simp only [Antipodal,east_eq,north_eq] at hf
    rw [hab.image r]
    apply Prod.ext <;> apply Complex.ext <;>
      simp [hf.1,hf.2.1,hf.2.2.1,hf.2.2.2] <;> split <;> simp [neg_div]
  have hm := horizontal_motion lee m hs hz'
  have hX : 2*inner ℝ east x.2*s = orient rev*π/frequency r :=
    add_left_cancel ((hm s (right_mem_Icc.mpr hs.le)).2.symm.trans he.1)
  have htime := half_time h lee hs (orient_abs rev) hc (by linarith [m.chan.aperture]) he hz'
    (fun t ht => (hm t ht).1) hX
  refine ⟨s,hs,htime,hend,?_⟩
  have hj := hab.valid ha hb
  have hleft := (corridor_port h hj hab.labels hz).1
  have hr := hab.opposite.labels
  rw [min_comm] at hr
  have hright := (corridor_port h hj hr hpt).1
  have ht₀ (t : ℝ) (ht : t ∈ Icc 0 s) : (F t).1.re = x.1.re + 2*x.2.re*t := by
    simpa only [east_eq] using (hm t ht).2
  have ht₁ := ht₀ s (right_mem_Icc.mpr hs.le)
  rw [hend] at ht₁
  change (shift r b a x.1).re = x.1.re + 2*x.2.re*s at ht₁
  rw [ht₁] at hright
  intro t ht
  have hh := (hz' t ht).2
  rw [north_eq] at hh
  refine ⟨?_,hh⟩
  change (F t).1.re ∈ _
  rw [ht₀ t ht]
  rcases le_total 0 (2*x.2.re) with hu|hu
  · constructor
    · exact lt_add_of_lt_of_nonneg hleft.1 (mul_nonneg hu ht.1)
    · exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.2 hu)) hright.2
  · constructor
    · exact lt_of_lt_of_le hright.1 (add_le_add le_rfl (mul_le_mul_of_nonpos_left ht.2 hu))
    · exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hu ht.1))
        hleft.2

theorem orient_not (rev : Bool) : orient (!rev) = -orient rev := by
  cases rev <;> simp [orient]

theorem backward_transit (m : Margin h δ) (hab : Hop rev a b) (ha : a < 2^r) (hb : b < 2^r)
    {x : ℂ × ℂ} (hz : x.1 ∈ port h b) (hc : (medium h).Char x)
    (hp : 1-4*δ ≤ orient rev * inner ℝ east x.2) :
    Transit (medium h) lee (frequency r) (corridor h (min a b)) (reverseP x)
      (reverseP (shift r a b x.1,conj x.2)) := by
  have hc' : (medium h).Char (reverseP x) := by
    simpa only [Model.Char,reverseP,norm_neg] using hc
  have hp' : 1-4*δ ≤ orient (!rev) * inner ℝ east (reverseP x).2 := by
    simpa only [reverseP,orient_not,inner_neg_right,neg_mul_neg] using hp
  simpa only [min_comm b a,reverseP,map_neg] using
    forward_transit lee m hab.opposite hb ha (x:=reverseP x) hz hc' hp'

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
