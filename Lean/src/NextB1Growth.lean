import NextB1Uniform

/-! Extract a single lower and upper bound for j(x,y)/|x-y| from the
same family that enters the inverse argument. The estimate is valid
up to the closed boundary of the larger disk. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Jets
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces
open Helmholtz.Paper.Stationary (PairX Distinct gapRadius)
open Helmholtz.P1S5Polar (Polar Coeffs coords radius radius_pos)
open Helmholtz.WFB1.Jacobi (Path coeff_area scaled scaled_cont solve solve_regular system_unit_all)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 2400000

variable {A : Type} [MetricSpace A] [CompactSpace A] {R : ℝ} {m : A → Medium}
  {x y : Plane} {n : Medium} {s : Survey} {c C r : ℝ}

def jacRatio (n : Medium) (p : Polar) :=
  (corrected n (g n)).D p * (corrected n (g n)).J p

theorem PolarJets.ratio (h : PolarJets m R)
    (hd : ∀ k, SimpleDisc (m k) R) (hn : ∀ k, ContDiff ℝ 4 (m k).n)
    (hf : ∀ k, Unfocal (m k) R) :
    ContinuousOn (fun q : A × Polar => jacRatio (m q.1) q.2) (patch A R) := by
  obtain ⟨_,hp⟩ := h.data hd hn hf
  have hs : Continuous solve := continuous_iff_continuousAt.mpr fun F =>
    (solve_regular (m:=2) (system_unit_all F)).continuousAt
  have hc := (((ContinuousMap.evalCLM ℝ (1:I) : Path →L[ℝ] ℝ).continuous.comp hs).comp_continuousOn
    (scaled_cont hp))
  have he (q : A × Polar) : jacRatio (m q.1) q.2 =
      (g (m q.1)).D q.2 * solve
        (scaled (fun k => g (m k)) (fun k => profile (m k)) q) 1 := by
    rw [jacRatio,corrected,coeff_area,scaled,smul_smul]
    rw [show q.2.2.1*q.2.2.1*((g (m q.1)).D q.2*(g (m q.1)).D q.2) =
        (q.2.2.1*(g (m q.1)).D q.2)*(q.2.2.1*(g (m q.1)).D q.2) by ring]
    rfl
  simp_rw [he]
  exact hp.distance.mul hc

def Comparable (n : Medium) (R c C : ℝ) : Prop :=
  ∀ x y : Plane, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y →
    c * ‖x-y‖ ≤ spreading n x y ∧ spreading n x y ≤ C * ‖x-y‖

theorem PolarJets.compare (h : PolarJets m R)
    (hd : ∀ k, SimpleDisc (m k) R) (hn : ∀ k, ContDiff ℝ 4 (m k).n)
    (hf : ∀ k, Unfocal (m k) R) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ k, Comparable (m k) R c C := by
  obtain ⟨d,B,hd',hB,_⟩ := h.constants hd hn hf
  obtain ⟨M,hM⟩ := (patch_compact A R).exists_bound_of_continuousOn (h.ratio hd hn hf)
  refine ⟨d*d,|M|+1,mul_pos hd' hd',by positivity,?_⟩
  intro k x y hx hy he
  have hp := sector_pair hx hy he
  have hgood := hB k (x,y) he hx hy
  have h₁ : d*d ≤ jacRatio (m k) (coords (x,y)) :=
    mul_le_mul hgood.hd hgood.hj hd'.le (hd'.le.trans hgood.hd)
  have h₂ : jacRatio (m k) (coords (x,y)) ≤ |M|+1 :=
    (le_abs_self _).trans ((hM (k,coords (x,y)) ⟨mem_univ _,hp⟩).trans
      ((le_abs_self _).trans (by linarith)))
  have hv : spreading (m k) x y = jacRatio (m k) (coords (x,y)) * ‖x-y‖ := by
    rw [((expansion (hn k) R).pair hx hy he).1,jacRatio,radius,norm_sub_rev x y]
    ring
  rw [hv]
  exact ⟨mul_le_mul_of_nonneg_right h₁ (norm_nonneg _),
    mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)⟩

theorem Comparable.growth (h : Comparable n R c C) (hr : r ≤ R) (hc : s.c ≤ c)
    (hj : s.j n = spreading n) (q : PairX) (hq : Distinct r q) :
    s.c * gapRadius q ≤ (s.model n).jacobi q := by
  change s.c * ‖q.1-q.2‖ ≤ s.j n q.1 q.2
  rw [hj]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
    (h _ _ ((mem_ball_zero_iff.mp hq.1).le.trans hr)
      ((mem_ball_zero_iff.mp hq.2.1).le.trans hr) hq.2.2).1

theorem Comparable.arc (h : Comparable n R c C) (hC : 0 < C) (hr : s.b ≤ R)
    (hj : s.j n = spreading n) (hx : x ∈ ball (0:Plane) s.D) (t : ℝ) :
    (s.model n).fromBoundary x t ≤ C * (2*R) := by
  let y := PhaseLift.Single.boundaryPoint s.b t
  have hy : ‖y‖ = s.b :=
    PhaseLift.Single.boundary_radius (zero_lt_one.trans (s.hd.trans s.hb)) t
  have hx' := (mem_ball_zero_iff.mp hx).trans s.hb
  have he : y ≠ x := by
    intro he
    rw [he] at hy
    exact hx'.ne hy
  change s.j n y x ≤ _
  rw [hj]
  exact (h y x (hy.trans_le hr) (hx'.le.trans hr) he).2.trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le y x).trans (by linarith)) hC.le)

#print axioms PolarJets.compare
#print axioms Comparable.arc
end Helmholtz.Simple.Upper.Incoming.Boundary.Jets
end
