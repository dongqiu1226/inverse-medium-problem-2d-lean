import PlaneInterior
import FlatTests21
import HourCCone

/-! An unmasked fixed symbol equal to one near the test point
is already covered by disk wavefront tests. The spatial mask at
the input is removed by pseudolocality; at the output it is
removed by literal equality in a neighbourhood. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace
open Helmholtz.Instability.Sphere
open PhysicalPropagation
variable {A : Op ℂ LocalOp} {t : ℕ → ℝ}
local notation "X" => Waves area
set_option maxHeartbeats 2000000

theorem mask_difference {V : Set ℂ} {x : PhasePt} (ho : IsOpen V) (hx : x.1 ∈ V)
    {φ : C(ℂ,ℝ)} (one : ∀ z ∈ V, φ z = 1) (u : ℕ → X) :
    silent t (fun i => u i - spatial φ (u i)) x := by
  apply silent_on ho hx
  intro i
  filter_upwards [Lp.coeFn_sub (u i) (spatial φ (u i)),
    pointwise_ae area (value φ) (u i)] with z ha hb
  intro hz
  change spatial φ (u i) z = _ at hb
  rw [ha,Pi.sub_apply,hb]
  simp [value,one _ hz]

theorem test_growth (hA : ZeroEstimate A) (ht : ∀ i, 0 < t i)
    (hz : Tendsto t atTop (𝓝 0)) {u : ℕ → X} (hu : Moderate t u)
    {b : Slice ℂ} (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    Moderate t (fun i => realOp A (t i) b (u i)) := by
  obtain ⟨m,C,hC,h⟩ := hu
  obtain ⟨D,hD⟩ := hA t ht hz (fun _ => b) (smooth_sequence hs hc)
  refine ⟨m,|D| * C,by positivity,?_⟩
  filter_upwards [h,hD] with i hi hj
  rw [mul_assoc]
  exact ((realOp A (t i) b).le_opNorm _).trans
    (mul_le_mul (hj.trans (le_abs_self _)) hi (norm_nonneg _) (abs_nonneg _))

theorem unmask_unit (hA : ZeroEstimate A) (loc : Localization A)
    (ps : Pseudolocal A) (front : DiskWavefront A) : OffWindow.UnitCutoff A := by
  intro t ht ha hz u hu b hs hc x hx hb
  obtain ⟨φ,hφ,hcφ,hsφ,h1⟩ := base_plateau (isCompact_singleton (x:=x.1))
    Metric.isOpen_ball (singleton_subset_iff.mpr (show x.1 ∈ Metric.ball (0:ℂ) 4 by simpa using hx))
  have hφ1 := h1 x.1 (mem_singleton _)
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp (show {z | φ z = 1} ∈ 𝓝 x.1 from hφ1)
  have one (z) (hz : z ∈ V) : φ z = 1 := hV hz
  let s : Sym := fun _ => (b,0)
  have h0 : HasCompactSupport (0 : Slice ℂ) :=
    HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)
  have he (n : ℕ) (y : PhasePt) : valueAt s n y = (b y:ℂ) := by simp [s,valueAt]
  have wm := (front t ht ha hz φ hφ hcφ hsφ s (smooth_sequence hs hc)
    (smooth_sequence (a:=(0:Slice ℂ)) contDiff_const h0)
    ⟨tsupport b,hc.isCompact,fun n y hy => by
      rw [he,image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero]⟩ u hu).2.2 x hx hφ1
    ⟨{y | b y = 1},hb,Eventually.of_forall (fun n y hy => by
      rw [he,show b y = 1 from hy,Complex.ofReal_one])⟩
  let R := fun i => realOp A (t i) b
  let v := fun i => R i (spatial φ (u i))
  have hmask : silent t (fun i => u i - spatial φ (v i)) x := by
    simpa only [disk,s,map_zero,smul_zero,add_zero,comp_apply] using wm
  have hd : silent t (fun i => u i - v i) x := by
    have hdiff := silent_sub hmask (mask_difference ho hxV one v)
    convert hdiff using 1
    funext i
    abel
  let w := fun i => u i - spatial φ (u i)
  have diff (v : ℕ → X) (hv : Moderate t v) : Moderate t (fun i => u i - v i) := by
    simpa only [sub_eq_add_neg,_root_.neg_apply,id_apply] using
      add_growth ht hz hu (mod_op ht hv (-(ContinuousLinearMap.id ℂ X)))
  have mw : Moderate t w := diff _ (mod_op ht hu (spatial φ))
  have hw : x ∉ WF A t w :=
    (loc t ht ha hz _ mw x hx).mpr (mask_difference ho hxV one u)
  have hs' : silent t (fun i => R i (w i)) x := by
    apply (loc t ht ha hz _ (test_growth hA ht hz mw hs hc) x hx).mp
    exact fun h => hw (ps t ht ha hz _ mw b hs hc x h hx).1
  apply (loc t ht ha hz _ (diff _ (test_growth hA ht hz hu hs hc)) x hx).mpr
  have hh := silent_sub hd hs'
  convert hh using 1
  funext i
  simp only [R,w,v,map_sub]
  abel

#print axioms unmask_unit
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
