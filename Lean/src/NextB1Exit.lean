import NextB1LapInverse

/-! The lifted exit map is the inverse of the terminal-momentum map.
Continuous extension at grazing and the exact first exit identify the
geometric input used in Lemmas 5.3, 5.5 and 5.6. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Rigidity (incidence incidence_zero incidence_end incidence_continuous
  momentum phases circulation circulation_pos Traces)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2250000
variable {b s p u R : ℝ} {n : Medium}

open Classical in
def turn (b : ℝ) (n : Medium) : Traces := fun s p =>
  if h : ∃ u ∈ lapClosed b, incidence b n.n s u = p then h.choose else 0

theorem SmoothDisk.turn_spec (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (s : ℝ) (hp : p ∈ phases) :
    turn b n s p ∈ lapClosed b ∧ incidence b n.n s (turn b n s p) = p := by
  have hl := zero_lt_one.trans hb
  have hu : ∃ u ∈ lapClosed b, incidence b n.n s u = p :=
    intermediate_value_Icc' (circulation_pos hl).le
      (incidence_continuous hb (collar _ _) (h.away hb hR) s)
      (show p ∈ Icc (incidence b n.n s (circulation b)) (incidence b n.n s 0) by
        rw [incidence_zero,incidence_end hl]; exact hp)
  unfold turn
  rw [dif_pos hu]
  exact hu.choose_spec

theorem SmoothDisk.turn_cont (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (s : ℝ) : ContinuousOn (turn b n s) phases :=
  closed_inverse isCompact_Icc (incidence_continuous hb (collar _ _) (h.away hb hR) s)
    (h.closed_angle hb hR s) (fun _ hp => h.turn_spec hb hR s hp)

theorem SmoothDisk.turn_open (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (s : ℝ) (hp : p ∈ momentum) : turn b n s p ∈ Ioo (0:ℝ) (circulation b) := by
  obtain ⟨hu,he⟩ := h.turn_spec hb hR s (Ioo_subset_Icc_self hp)
  refine ⟨hu.1.lt_of_ne ?_,hu.2.lt_of_ne ?_⟩
  · intro hz
    rw [← hz,incidence_zero] at he
    exact hp.2.ne' he
  intro hz
  rw [hz,incidence_end (zero_lt_one.trans hb)] at he
  exact hp.1.ne he

theorem SmoothDisk.exit (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    ExitChart b n (turn b n) := by
  refine ⟨h.turn_cont hb hR,?_,?_⟩
  · intro s u hu
    have hp := (h.arrival hb hR s hu).1
    obtain ⟨hv,he⟩ := h.turn_spec hb hR s (Ioo_subset_Icc_self hp)
    exact ⟨_,hp,h.closed_angle hb hR s hv (Ioo_subset_Icc_self hu) he⟩
  intro s p hp
  have hu := h.turn_open hb hR s hp
  have he := (h.arrival hb hR s hu).2
  rw [(h.turn_spec hb hR s (Ioo_subset_Icc_self hp)).2] at he
  exact ⟨hu,he⟩

theorem SmoothDisk.chart (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    LapChart b n (turn b n) :=
  ⟨hb,smaller h.simple hb.le hR.le,h.away hb hR,h.exit hb hR⟩

theorem SmoothDisk.grazing (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) (s : ℝ) :
    turn b n s (-1) = circulation b ∧ turn b n s 1 = 0 := by
  have h₀ := zero_lt_one.trans hb
  have hl := (circulation_pos h₀).le
  have hp : (-1:ℝ) ≤ 1 := by norm_num
  obtain ⟨hm,hm'⟩ := h.turn_spec hb hR s (left_mem_Icc.mpr hp)
  obtain ⟨hn,hn'⟩ := h.turn_spec hb hR s (right_mem_Icc.mpr hp)
  exact ⟨h.closed_angle hb hR s hm (right_mem_Icc.mpr hl)
    (hm'.trans (incidence_end h₀ n.n s).symm),h.closed_angle hb hR s hn
    (left_mem_Icc.mpr hl) (hn'.trans (incidence_zero b n.n s).symm)⟩

#print axioms SmoothDisk.chart
#print axioms SmoothDisk.grazing
end Helmholtz.Simple.Upper.Incoming.Boundary
end
