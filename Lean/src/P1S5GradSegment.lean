import P1S5RawGrad
import Helmholtz.P1S5Bridge

/-!
Class C. Lemma 5.9, source/main.tex 3011–3018, 3072–3081.
For the actual generator the segment formula holds simultaneously
at every angular order allowed by the reserve of derivatives.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Flow Helmholtz.P1S5Angular Real Set Metric Filter MeasureTheory
open scoped Topology
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1600000

def segmentPt (z y : Plane) (x : ℝ) := z+x • (y-z)

variable {G : Plane → ℂ} {d k l D : ℕ} {κ c h m : ℝ} {y z : Plane}

theorem segment_disk (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖segmentPt z y x‖ ≤ 1 := by
  rw [show segmentPt z y x = (1-x) • z + x • y by unfold segmentPt;module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hx.2),
    Real.norm_of_nonneg hx.1]
  nlinarith [hx.1,hx.2]

theorem segment_base (hg : ContDiff ℝ D G) (hn : k+1 < D)
    (κ h m : ℝ) (z y : Plane) (θ : ℝ) :
    let a := datum G κ h m
    let f := fun x => rawGrad (a (segmentPt z y x) θ) k 0 (y-z) θ
    Continuous f ∧ a y θ k 0 - a z θ k 0 = ∫ x, f x ∂segMeasure := by
  let p := intercept z θ
  let d := intercept (y-z) θ
  let F := fun x => iteratedDeriv k (generator G κ h m θ) (p+x*d)
  let H := fun x => (d:ℂ)*iteratedDeriv (k+1) (generator G κ h m θ) (p+x*d)
  have he : (fun x => rawGrad (datum G κ h m (segmentPt z y x) θ) k 0 (y-z) θ) = H := by
    funext x
    have hp : intercept (segmentPt z y x) θ = p+x*d := by
      simp only [p,d,segmentPt,intercept,PiLp.add_apply,PiLp.smul_apply,
        PiLp.sub_apply,smul_eq_mul]
      ring
    simp only [raw_zero,datum,component,iteratedDeriv_zero,atPoint,hp]
    rfl
  have hF (x : ℝ) : HasDerivAt F (H x) x :=
    along_intercept hg (by omega) κ h m θ p d x
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun x =>
    ((along_intercept hg hn κ h m θ p d x).const_mul (d:ℂ)).continuousAt
  dsimp only
  rw [he]
  refine ⟨hH,?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hF x) (hH.intervalIntegrable (0:ℝ) 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  have hp : p+1*d = intercept y θ := by
    simp only [p,d,intercept,PiLp.sub_apply]
    ring
  simpa only [datum,component,iteratedDeriv_zero,atPoint,F,hp,zero_mul,
    add_zero,segMeasure] using h.symm

theorem raw_upper (hg : ConeDecay G c D) (hd : 2*(k+1+l)+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (κ m : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : Plane, ‖w‖ ≤ 1 → ∀ v t,
      ‖rawGrad (datum G κ h m w t) k l v t‖ ≤ B * ‖v‖ := by
  obtain ⟨A,hA,ha⟩ := generator_bound hg (r:=k+1+l) (J:=0) (by omega) κ m
  let b := fun j => A*h^gweight (m-5/2) (k+1) j*1
  refine ⟨∑ i ∈ Finset.range (l+1), (l.choose i:ℝ)*2*b (l-i),?_,?_⟩
  · have hp := hh.1
    unfold b
    positivity
  intro w hw v t
  exact raw_norm _ k l v t (B:=b) (fun j hj => (ha h hh w hw t).1 _ _ (by omega))

theorem raw_segment (hg : ConeDecay G c D) (hd : 2*(k+1+l)+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) (κ m θ : ℝ) :
    let a := datum G κ h m
    let f := fun x => rawGrad (a (segmentPt z y x) θ) k l (y-z) θ
    Integrable f segMeasure ∧ a y θ k l - a z θ k l = ∫ x, f x ∂segMeasure := by
  let a := datum G κ h m
  have ht (w : Plane) (hw : ‖w‖ ≤ 1) : DataChain (a w) (k+1+l) :=
    datum_chain hg (by omega) κ m hh hw
  refine segment_stack (L:=l) (f:=fun j t => a y t k j - a z t k j)
    (g:=fun j t x => rawGrad (a (segmentPt z y x) t) k j (y-z) t)
    (fun t => (segment_base hg.2.1 (k:=k) (by omega) κ h m z y t).1.aestronglyMeasurable)
    (fun t => (segment_base hg.2.1 (k:=k) (by omega) κ h m z y t).2)
    ?_ ?_ ?_ l le_rfl θ
  · intro j hj
    obtain ⟨B,hB,hb⟩ := raw_upper hg (k:=k) (l:=j) (by omega) hh κ m
    exact ⟨B*‖y-z‖,fun x hx => hb _ (segment_disk hz hy hx) _⟩
  · intro j hj t
    exact (ht y hy k j (by omega) t).sub (ht z hz k j (by omega) t)
  intro j hj x hx t
  exact raw_deriv (ht _ (segment_disk hz hy hx)) (by omega) _ _

#print axioms segment_disk
#print axioms segment_base
#print axioms raw_upper
#print axioms raw_segment
end Helmholtz.P1S5Cone
end
