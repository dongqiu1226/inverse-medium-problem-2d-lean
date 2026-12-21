import NextB1ActualFlight

/-! Invert the tangential coordinate on the closed lap. The compact
inverse also gives the two one-sided grazing limits. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Rigidity (incidence incidence_zero incidence_end incidence_continuous
  momentum phases circulation circulation_pos Traces)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2200000
variable {b s t u w R : ℝ} {n : Medium}

theorem closed_inverse {f g : ℝ → ℝ} {K S : Set ℝ} (hk : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K) (hg : ∀ p ∈ S, g p ∈ K ∧ f (g p) = p) :
    ContinuousOn g S := by
  intro p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := K ∩ {z | ε ≤ dist z (g p)}
  have hc : IsCompact B :=
    hk.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hd := (hc.image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  have he : p ∉ f '' B := by
    rintro ⟨z,⟨hz,hz'⟩,he⟩
    have h := hi hz (hg p hp).1 (he.trans (hg p hp).2.symm)
    exact hε.not_ge (by simpa [h] using hz')
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hd.isOpen_compl.mem_nhds he)] with q hq hq'
  by_contra! ht
  exact hq' ⟨g q,⟨(hg q hq).1,ht⟩,(hg q hq).2⟩

def lapClosed (b : ℝ) := Icc (0:ℝ) (circulation b)

theorem SmoothDisk.closed_angle (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) (s : ℝ) :
    InjOn (incidence b n.n s) (lapClosed b) := by
  have hl := zero_lt_one.trans hb
  have h₁ (u : ℝ) (hu : u ∈ lapClosed b) :
      incidence b n.n s u = 1 → u = 0 := by
    intro he
    rcases hu.1.eq_or_lt with hz|hz
    · exact hz.symm
    rcases hu.2.eq_or_lt with h₀|h₀
    · rw [h₀,incidence_end hl] at he
      norm_num at he
    exact ((h.arrival hb hR s ⟨hz,h₀⟩).1.2.ne he).elim
  have h₂ (u : ℝ) (hu : u ∈ lapClosed b) :
      incidence b n.n s u = -1 → u = circulation b := by
    intro he
    rcases hu.2.eq_or_lt with hz|hz
    · exact hz
    rcases hu.1.eq_or_lt with h₀|h₀
    · rw [← h₀,incidence_zero] at he
      norm_num at he
    exact ((h.arrival hb hR s ⟨h₀,hz⟩).1.1.ne' he).elim
  intro u hu w hw he
  rcases hu.1.eq_or_lt with hz|hz
  · rw [← hz,incidence_zero] at he
    exact hz.symm.trans (h₁ w hw he.symm).symm
  rcases hu.2.eq_or_lt with hr|hr
  · rw [hr,incidence_end hl] at he
    exact hr.trans (h₂ w hw he.symm).symm
  have hp := (h.arrival hb hR s (u:=u) ⟨hz,hr⟩).1
  rcases hw.1.eq_or_lt with ha|ha
  · rw [← ha,incidence_zero] at he
    exact (hp.2.ne he).elim
  rcases hw.2.eq_or_lt with ha'|ha'
  · rw [ha',incidence_end hl] at he
    exact (hp.1.ne' he).elim
  exact h.unique_angle hb hR s ⟨hz,hr⟩ ⟨ha,ha'⟩ he

#print axioms closed_inverse
#print axioms SmoothDisk.closed_angle
end Helmholtz.Simple.Upper.Incoming.Boundary
end
