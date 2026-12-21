import NextB1Dirichlet

/-! Calculate the common scalar field for two critical destinations.
All IVPs are read from the same curvature profile, including in the
case where the second point comes first. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Paper.Stationary (PairX Distinct gapRadius)
open Helmholtz.Paper.Stationary.Critical (JacobiAlong angleFloor angleFloor_pos transverse)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius)
open scoped Topology Real ContDiff
set_option maxHeartbeats 3700000

variable {n : Medium} {b r R t : ℝ} {x y : Plane} {s : Survey}

theorem Physical.same_field (h : Physical s R) (H : NormalVariationFormula)
    (hn : ContDiff ℝ 4 n.n) (hd : SmoothDisk n R) (hf : Jets.Unfocal n R)
    (hr : 1 < r) (hb : r < s.b) (hx : ‖x‖ < r) (hy : ‖y‖ < r) (hne : x ≠ y)
    (he : aim s.b n x t = aim s.b n y t) :
    JacobiAlong (s.model n) s.b (aim s.b n) (x,y) t := by
  let b := s.b
  let z := boundaryPoint b t
  let d := distance n z x
  let a := distance n z y
  let T := max d a
  let Z := fromArc b n x t
  have hb' := hr.trans hb
  have hx' := hx.trans hb
  have hy' := hy.trans hb
  have hs := smaller hd.simple hb'.le h.radius.le
  obtain ⟨hu,h₁,h₂,h₃,h₄⟩ := through_ray hb' hs hx' hy' he
  have hu' : UnitRay b n z (aim b n x t) Z := hu
  have hd' : d ∈ Ioc (0:ℝ) T := ⟨h₁,le_max_left _ _⟩
  have ha' : a ∈ Ioc (0:ℝ) T := ⟨h₂,le_max_right _ _⟩
  have hT := hd'.1.trans_le hd'.2
  have hm : Z = fromArc b n y t := by
    change traceRay n z (aim s.b n x t) = traceRay n z (aim s.b n y t)
    rw [he]
  have hw := hd.arc_variation H hn hb' h.radius hx' hT (Ioc_subset_Icc_self hd')
  have hv := hd.arc_variation H hn hb' h.radius hy' hT (Ioc_subset_Icc_self ha')
  rw [← hm] at hv
  obtain ⟨j,p,hj,hj₀,hp₀⟩ := dirichlet (hu'.curved hn) hT
  obtain ⟨f,g,hfg,hf₀,hg₀,hfx⟩ := hw
  have hf' : f 0 ≠ 0 := by
    rw [hf₀,transverse]
    have hc := (h.heading hd hr hb).cosine hr hb (mem_ball_zero_iff.mpr hx) t
    exact neg_ne_zero.mpr (((angleFloor_pos hr hb).trans_le hc.2.1).trans_eq hc.1).ne'
  obtain ⟨c,k,hg⟩ := basis_of_transverse hfg hj hj₀ hp₀ hf'
  have hx₀ := (hd.arc_pair hb' h.radius hx' t).2
  have hy₀ := (hd.arc_pair hb' h.radius hy' t).2
  have hz : ‖z‖ < R := (boundary_radius (zero_lt_one.trans hb') t).trans_lt h.radius
  have hJx := hu'.field_read hn hj hj₀ hp₀ hd' h₃ hx'.le hx₀ h.radius
  have hJy := hu'.field_read hn hj hj₀ hp₀ ha' h₄ hy'.le hy₀ h.radius
  have hwrite : (Z d).1 = x := h₃
  have hwrite' : (Z a).1 = y := h₄
  have hxy := hu'.ordered_both hn hg h.radius hf hd.simple
    (Ioc_subset_Icc_self hd') (Ioc_subset_Icc_self ha')
    ((congrArg norm hwrite).trans_le hx'.le) ((congrArg norm hwrite').trans_le hy'.le)
    (fun hq => hne (hwrite.symm.trans (hq.trans hwrite')))
  rw [hwrite,hwrite'] at hxy
  have hpx : 0 < j d := by
    rw [← hJx,localJ_eq hz (hx'.trans h.radius) hx₀]
    exact hf _ _ hz.le (hx'.trans h.radius).le hx₀
  have hpy : 0 < j a := by
    rw [← hJy,localJ_eq hz (hy'.trans h.radius) hy₀]
    exact hf _ _ hz.le (hy'.trans h.radius).le hy₀
  have htx : (s.model n).travel x t = d := hd.arc_time hb' h.radius hx' t
  have hty : (s.model n).travel y t = a := hd.arc_time hb' h.radius hy' t
  unfold JacobiAlong
  dsimp only
  rw [htx,hty]
  refine ⟨T,curvatureTime n Z,c,k,j,p,hg,Ioc_subset_Icc_self hd',Ioc_subset_Icc_self ha',
    ⟨f,g,hfg,hf₀,hg₀,hfx⟩,hv,hpx,hpy,?_,?_,?_⟩
  · change s.j n z x = _
    rw [h.jacobi]
    exact hJx
  · change s.j n z y = _
    rw [h.jacobi]
    exact hJy
  change Paper.Stationary.Critical.OrderedJacobi _ _ _ _ (s.j n x y)
  rw [h.jacobi]
  exact hxy

theorem Physical.geodesics (h : Physical s R) (H : NormalVariationFormula)
    (hn : ContDiff ℝ 4 n.n) (hd : SmoothDisk n R) (hf : Jets.Unfocal n R)
    (hr : s.D < r) (hb : r < s.b) (hc : s.c ≤ angleFloor s.b r)
    {c C : ℝ} (hj : Jets.Comparable n R c C) (hl : s.c ≤ c) :
    Adaptive.Geodesics s n (aim s.b n) r := by
  have hr' := s.hd.trans hr
  have hd' := smaller hd.simple (hr'.trans hb).le h.radius.le
  have hv {x : Plane} (hx : x ∈ ball (0:Plane) s.D) :=
    (mem_ball_zero_iff.mp hx).trans s.hb
  refine ⟨hr,hb,hc,h.heading hd hr' hb,?_,?_,?_,?_,?_⟩
  · intro q hq t he
    exact h.same_field H hn hd hf hr' hb (mem_ball_zero_iff.mp hq.1)
      (mem_ball_zero_iff.mp hq.2.1) hq.2.2 he
  · intro q hq
    have hx := (mem_ball_zero_iff.mp hq.1).trans (hb.trans h.radius)
    have hy := (mem_ball_zero_iff.mp hq.2.1).trans (hb.trans h.radius)
    change s.c * ‖q.1-q.2‖ ≤ s.j n q.1 q.2
    rw [h.jacobi,localJ_eq hx hy hq.2.2]
    exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
      (hj _ _ hx.le hy.le hq.2.2).1
  · rintro ⟨x,y⟩ hp e
    rw [h.ends,guardEnd_eq (hv hp.1) (hv hp.2.1) hp.2.2]
    exact end_direction (hr'.trans hb) hd' (hv hp.1) (hv hp.2.1) hp.2.2 e
  · rintro ⟨x,y⟩ hp t he
    obtain ⟨e,he'⟩ := through_arc (hr'.trans hb) hd' (hv hp.1) (hv hp.2.1) hp.2.2 he
    refine ⟨e,?_⟩
    rw [h.ends,guardEnd_eq (hv hp.1) (hv hp.2.1) hp.2.2]
    exact he'
  rintro ⟨x,y⟩ hp e
  simp only [h.ends,guardEnd_eq (hv hp.1) (hv hp.2.1) hp.2.2]
  exact end_separate (hr'.trans hb) hd' (hv hp.1) (hv hp.2.1) hp.2.2 e

#print axioms Physical.same_field
#print axioms Physical.geodesics
end Helmholtz.Simple.Upper.Incoming.Boundary
end
