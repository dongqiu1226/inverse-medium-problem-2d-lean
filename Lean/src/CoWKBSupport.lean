import CoWKBLeibniz

/-! Paper 1532. The boundary terms vanish because each amplitude stays
inside the physical support of the differentiated spatial cutoff. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {Y : Velocity} {r d f : Amplitude} {S : Set Plane}

theorem step_support (Y : Velocity) (r d f : Amplitude) :
    tsupport (ibp Y r d f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have hz : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
    by_contra hh
    exact hy (subset_closure (show y ∈ Function.support f from hh))
  have hD : fderiv ℝ f x = 0 := by rw [hz.fderiv_eq]; simp
  apply hx
  simp [ibp,alongY,hD,hz.eq_of_nhds]

theorem compact_step (Y : Velocity) (r d : Amplitude) (hf : HasCompactSupport f) :
    HasCompactSupport (ibp Y r d f) :=
  IsCompact.of_isClosed_subset hf (isClosed_tsupport _) (step_support _ _ _ _)

theorem powers_support (n : ℕ) (Y : Velocity) (r d f : Amplitude) :
    tsupport (ibpPower Y r d n f) ⊆ tsupport f := by
  induction n generalizing f with
  | zero => exact Subset.rfl
  | succ n ih => exact (ih _).trans (step_support _ _ _ _)

theorem jetBound.smooth_one {n : ℕ} {A : ℝ} (h : jetBound Y S (n+1) A f)
    (hs : tsupport f ⊆ S) : ContDiff ℝ 1 f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ S
  · exact (h.1 x hx).2
  have ho : x ∉ tsupport f := fun hh ↦ hx (hs hh)
  have hz : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds ho] with y hy
    by_contra hh
    exact hy (subset_closure (show y ∈ Function.support f from hh))
  exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq hz

#print axioms step_support
#print axioms compact_step
#print axioms powers_support
#print axioms jetBound.smooth_one
end Helmholtz.Paper.WKB
end
