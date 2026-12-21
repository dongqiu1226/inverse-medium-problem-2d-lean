import NextA2Band
import CnJetsOnGraph
import CnUnitaryPlane
import CnPlanePair
import Helmholtz.P1S4Weight

/-! The two fixed transition annuli for local H² interpolation
and point evaluation. The cutoff acts only on the physical side. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Flat
open Set Filter MeasureTheory FourierTransform
open scoped Real ContDiff Topology
open Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Paper.SmoothRows

variable {r R C : ℝ} {a : Plane → ℂ}

theorem bounded (h : Here R a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖a x‖ ≤ C := by
  obtain ⟨D,hd⟩ := h.2.1.isCompact.exists_bound_of_continuousOn h.1.continuous.continuousOn
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro x
  by_cases hx : x ∈ tsupport a
  · exact (hd x hx).trans (le_max_left _ _)
  rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
  exact le_max_right _ _

theorem dx_here (h : Here R a) (i : Fin 2) : Here R (dx i a) := by
  have hs : tsupport (dx i a) ⊆ tsupport a := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hnot
    have he : a =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    apply hx
    simp [dx,he.fderiv_eq]
  exact ⟨dx_smooth i h.1,h.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans h.2.2⟩

theorem test_mul (h : Here R a) {b : Plane → ℂ} (hb : ContDiff ℝ ∞ b) :
    Here R (a*b) := by
  have hs : tsupport (a*b) ⊆ tsupport a := by
    apply closure_mono
    exact fun x hx => left_ne_zero_of_mul hx
  exact ⟨h.1.mul hb,h.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans h.2.2⟩

structure Bump (r R C : ℝ) where
  f : Plane → ℂ
  test : Here R f
  flat : ∀ x, ‖x‖ ≤ r → f x = 1
  base : ∀ x, ‖f x‖ ≤ C
  first : ∀ i x, ‖dx i f x‖ ≤ C
  second : ∀ i x, ‖dx i (dx i f) x‖ ≤ C

theorem bump (hr : 0 < r) (hR : r < R) :
    ∃ C : ℝ, 1 ≤ C ∧ Nonempty (Bump r R C) := by
  let b : ContDiffBump (0:Plane) := ⟨r,(r+R)/2,hr,by linarith⟩
  let f := fun x => (b x : ℂ)
  have h : Here R f := by
    have hs : tsupport f ⊆ tsupport b :=
      closure_mono (fun x hx h0 => hx (by simp [f,h0]))
    refine ⟨Complex.ofRealCLM.contDiff.comp b.contDiff,
      b.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans ?_⟩
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_ball (show (r+R)/2 < R by linarith)
  obtain ⟨A,_,ha⟩ := bounded h
  choose B hb hb' using fun i => bounded (dx_here h i)
  choose D hd hd' using fun i => bounded (dx_here (dx_here h i) i)
  let C := max 1 (max A (max (∑ i, B i) (∑ i, D i)))
  refine ⟨C,le_max_left _ _,⟨⟨f,h,?_,?_,?_,?_⟩⟩⟩
  · intro x hx
    have hmem : x ∈ Metric.closedBall (0:Plane) b.rIn := by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hx
    simp [f,b.one_of_mem_closedBall hmem]
  · exact fun x => (ha x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro i x
    exact (hb' i x).trans ((Finset.single_le_sum (fun j _ => hb j)
      (Finset.mem_univ i)).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
  · intro i x
    exact (hd' i x).trans ((Finset.single_le_sum (fun j _ => hd j)
      (Finset.mem_univ i)).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))

theorem Bump.dx_zero (b : Bump r R C) (i : Fin 2) (x : Plane) (hx : ‖x‖ < r) :
    dx i b.f x = 0 := by
  have he : b.f =ᶠ[𝓝 x] fun _ => (1:ℂ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact b.flat _ hy.le
  simp [dx,he.fderiv_eq]

end Helmholtz.Nontrapping.ShellGain.Arc.Flat
end
