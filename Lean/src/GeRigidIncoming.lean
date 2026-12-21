import GeRigidRate

/-!
Lemma 5.3, lines 1568–1571. Classification C.
Incoming tangential coordinate p is minus the first arclength
derivative. It extends by +1 and -1 on the two sides of grazing.
The free chord formula near both ends fixes the orientation.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {n : Index} {b s u : ℝ}

def incidence (b : ℝ) (n : Index) (s u : ℝ) :=
  if u = 0 then 1 else if u = circulation b then -1 else -entryRate (time b n) s (s+u)

theorem incidence_zero (b : ℝ) (n : Index) (s : ℝ) : incidence b n s 0 = 1 := by
  simp [incidence]

theorem incidence_end (hb : 0 < b) (n : Index) (s : ℝ) :
    incidence b n s (circulation b) = -1 := by
  simp [incidence,(circulation_pos hb).ne']

theorem incidence_open (n : Index) (hu : u ∈ Ioo (0:ℝ) (circulation b)) (s : ℝ) :
    incidence b n s u = -entryRate (time b n) s (s+u) := by
  simp [incidence,hu.1.ne',hu.2.ne]

theorem incidence_diff (hb : 0 < b) (ha : Away b n)
    (hu : u ∈ Ioo (0:ℝ) (circulation b)) (s : ℝ) :
    DifferentiableAt ℝ (incidence b n s) u := by
  have hd := (rate_regular (ha.germ (arc_distinct hb hu s))).differentiableAt one_ne_zero
  have hh : DifferentiableAt ℝ (fun v : ℝ ↦ (s,s+v)) u := by fun_prop
  apply (hd.comp u hh).neg.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  exact incidence_open n hv s

theorem free_entry (hb : 1 < b) (hn : CollarMedium b n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s u : ℝ, u ∈ Ioo (0:ℝ) (circulation b) →
      ‖boundaryPoint b (s+u) - boundaryPoint b s‖ < ρ →
      incidence b n s u = Real.cos (u/(2*b)) := by
  obtain ⟨ρ,hρ,hc⟩ := collar_distance hn hb
  have hp := zero_lt_one.trans hb
  refine ⟨ρ,hρ,?_⟩
  intro s u hu hshort
  let v := fun x ↦ s+u-x
  have hv : v s = u := by unfold v; ring
  have hd : HasDerivAt v (-1) s := (hasDerivAt_id' s).const_sub _
  have he : HasDerivAt (fun x ↦ 2*b*Real.sin (v x/(2*b))) (-Real.cos (u/(2*b))) s := by
    refine ((hd.div_const (2*b)).sin.const_mul (2*b)).congr_deriv ?_
    rw [hv]
    field_simp
    <;> ring
  have hc' : ContinuousAt (fun x ↦ ‖boundaryPoint b (s+u)-boundaryPoint b x‖) s :=
    (continuous_const.sub (boundary_continuous b)).norm.continuousAt
  have hu' : v s ∈ Ioo (0:ℝ) (circulation b) := by rw [hv]; exact hu
  have hw : (fun x ↦ time b n x (s+u)) =ᶠ[𝓝 s]
      fun x ↦ 2*b*Real.sin (v x/(2*b)) := by
    filter_upwards [hc'.tendsto.eventually (Iio_mem_nhds hshort),
      hd.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hu')]
      with x hx hx'
    exact (hc _ _ (boundary_radius hp x) (boundary_radius hp (s+u))
      (le_of_lt hx)).trans (arc_length (s := x) (t := s+u) hp hx')
  rw [incidence_open n hu s,entryRate,(he.congr_of_eventuallyEq hw).deriv,neg_neg]

#print axioms incidence_zero
#print axioms incidence_end
#print axioms incidence_open
#print axioms incidence_diff
#print axioms free_entry
end Helmholtz.Simple.Rigidity
end
