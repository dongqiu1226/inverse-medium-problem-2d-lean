import NextB1Nondegenerate

/-! A Borel representative for the Jacobi kernel. No measurable selection
of non-unique connecting geodesics outside the simple disk is needed. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Polar Joint coords radius radius_pos)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2500000

variable {n : Medium} {R : ℝ} {x y : Plane} {s : Survey}
    {A : Type} [MetricSpace A] [CompactSpace A] {m : A → Medium}

def openSeparated (R : ℝ) : Set Joint :=
  {q | ‖q.1‖ < R ∧ ‖q.2‖ < R ∧ q.1 ≠ q.2}

theorem openSeparated_open (R : ℝ) : IsOpen (openSeparated R) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_ne_fun continuous_fst continuous_snd))

def localJ (R : ℝ) (n : Medium) (x y : Plane) :=
  (openSeparated R).indicator (Function.uncurry (spreading n)) (x,y)

theorem localJ_eq (hx : ‖x‖ < R) (hy : ‖y‖ < R) (he : x ≠ y) :
    localJ R n x y = spreading n x y :=
  indicator_of_mem (show (x,y) ∈ openSeparated R from ⟨hx,hy,he⟩) _

theorem cutoff_measurable {E F : Type} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [Zero F] {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  apply measurable_of_isOpen
  intro V hV
  have ho : IsOpen (f ⁻¹' V ∩ U) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact inter_mem ((hf.continuousAt (hU.mem_nhds hx.2)) (hV.mem_nhds hx.1))
      (hU.mem_nhds hx.2)
  have he : U.indicator f ⁻¹' V = (f ⁻¹' V ∩ U) ∪
      ((fun _ : E => (0:F)) ⁻¹' V ∩ Uᶜ) := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [he]
  exact ho.measurableSet.union
    ((measurable_const hV.measurableSet).inter hU.measurableSet.compl)

theorem Jets.PolarJets.measurableJ (h : Jets.PolarJets m R)
    (hd : ∀ k, SimpleDisc (m k) R) (hn : ∀ k, ContDiff ℝ 4 (m k).n)
    (hf : ∀ k, Jets.Unfocal (m k) R) (k : A) :
    Measurable (Function.uncurry (localJ R (m k))) := by
  apply cutoff_measurable (openSeparated_open R) (f:=Function.uncurry (spreading (m k)))
  have hr : Continuous radius := (continuous_snd.sub continuous_fst).norm
  have hc : ContinuousOn coords (openSeparated R) := by
    refine continuous_fst.continuousOn.prodMk (hr.continuousOn.prodMk ?_)
    exact (hr.continuousOn.inv₀ (fun _ hp => (radius_pos hp.2.2).ne')).smul
      (continuous_snd.sub continuous_fst).continuousOn
  have hj := (h.ratio hd hn hf).comp
    (continuousOn_const.prodMk hc : ContinuousOn (fun p => (k,coords p)) (openSeparated R))
    (fun p hp => ⟨mem_univ _,sector_pair hp.1.le hp.2.1.le hp.2.2⟩)
  apply (hr.continuousOn.mul hj).congr
  intro p hp
  change spreading (m k) p.1 p.2 = radius p * Jets.jacRatio (m k) (coords p)
  rw [((Jets.expansion (hn k) R).pair hp.1.le hp.2.1.le hp.2.2).1,Jets.jacRatio,mul_assoc]

theorem localJ_symmetric (hd : SimpleDisc n R) (hn : ContDiff ℝ 4 n.n) (x y : Plane) :
    localJ R n x y = localJ R n y x := by
  by_cases h : (x,y) ∈ openSeparated R
  · rw [localJ_eq h.1 h.2.1 h.2.2,localJ_eq h.2.1 h.1 h.2.2.symm]
    exact (show ValidPair n R x y from ⟨hd,h.1.le,h.2.1.le⟩).spread_symm hn
  have h' : (y,x) ∉ openSeparated R := fun hh => h ⟨hh.2.1,hh.1,hh.2.2.symm⟩
  rw [localJ,localJ,indicator_of_notMem h,indicator_of_notMem h']

theorem localJ_full (hn : ContDiff ℝ 4 n.n) (hr : s.D ≤ R) (hj : s.j n = localJ R n) :
    FullIdentityE s n (corrected n (Jets.g n)) := by
  intro x hx y hy hxy
  have hx' := (mem_ball_zero_iff.mp hx).trans_le hr
  have hy' := (mem_ball_zero_iff.mp hy).trans_le hr
  rw [hj,localJ_eq hx' hy' hxy]
  exact (Jets.expansion hn R).pair hx'.le hy'.le hxy

theorem localJ_optical (hd : SimpleDisc n R) (hn : ContDiff ℝ 4 n.n)
    (hr : s.D ≤ R) (hj : s.j n = localJ R n) :
    OpticalIdentity s.D n (s.j n) (corrected n (Jets.g n)) := by
  intro x hx y hy hxy
  have he := localJ_full hn hr hj x hx y (ball_subset_ball s.hd.le hy) hxy
  rw [hj,localJ_symmetric hd hn y x]
  rw [hj] at he
  exact he

#print axioms Jets.PolarJets.measurableJ
#print axioms localJ_full
end Helmholtz.Simple.Upper.Incoming.Boundary
end
