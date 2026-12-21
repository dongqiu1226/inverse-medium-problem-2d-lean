import NextD1Stability
import HourDObserved
import CnMeasuredComparison
import WFA2Arc

/-! main.tex 222, 532–546, 1042–1049. The row estimate applies to
both measured media, so it is unnecessary to add the free medium to
the class. The angular measure is dθ and the disk radius is two. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open Helmholtz.Data Helmholtz.Direct.Comparison
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.HourD
open Helmholtz.Radial.Circle (ν CircleL2)
open Helmholtz.Paper.SmoothRows (anglesOf angleMass angular_mass row_dual_difference RowFamily)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (rowControl diskRow disk_eval)
open Helmholtz.Optimality.AngularParity.Disk (axis)
namespace Helmholtz.Main.Rows

variable {H : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {n m : Plane → ℝ} {S k a C : ℝ} {u v : TotalField} {F : Direct.Acoustic.Forward}
    {r s : RowFamily}

theorem observed (c : ClassicalFacts H) (ha : 0 < a)
    (hp : PhysicalCuts D G S) (hn : n ∈ G) (he : Eligible a n)
    (hk : 0 < k) (horig : OriginalMedium n) (hu : Observes F n k u) :
    ∀ x, anglesOf u (D.r n k) x := by
  have ht := observed_rows c.nicholson c.relations c.lippmann c.green herglotz hk
    horig hu
  have hcont (x : Plane) : Continuous (fun θ => conj (u x θ)) :=
    Complex.continuous_conj.comp (hu.1.comp (continuous_const.prodMk continuous_id))
  have hmem (x : Plane) : MemLp (fun θ => conj (u x θ)) 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm (hcont x).aestronglyMeasurable]
    exact compact_arc ((hcont x).norm.pow 2)
  let w (x : Plane) : CircleL2 := (hmem x).toLp _
  have hw (x : Plane) : anglesOf u w x := (hmem x).coeFn_toLp
  intro x
  have hb := row_dual_difference (hp.angular _ hn _ hk x) (hw x)
    (show (0:ℝ) ≤ 0 from le_rfl) (fun g => by
      rw [total_unique c.unique ha he hk (hp.total _ hn _ hk) ht g]
      simp)
  have heq : D.r n k x = w x := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa using hb) (norm_nonneg _)))
  change ∀ᵐ θ ∂ν, D.r n k x θ = conj (u x θ)
  rw [heq]
  exact hw x

theorem difference (hu : ∀ x, anglesOf u r x) (hv : ∀ x, anglesOf v s x)
    (x : Plane) : anglesOf (u-v) (r-s) x := by
  change ∀ᵐ θ ∂ν, (r x-s x) θ = conj (u x θ-v x θ)
  filter_upwards [hu x,hv x,Lp.coeFn_sub (r x) (s x)] with θ h₁ h₂ h₃
  rw [h₃,Pi.sub_apply,h₁,h₂,map_sub]

theorem column (hu : ∀ x, anglesOf u r x) (hv : ∀ x, anglesOf v s x)
    (hr : rowControl (diskRow 2 r) C) (hs : rowControl (diskRow 2 s) C)
    (k t : ℝ) : (∫ θ, ‖boundary k u t θ - boundary k v t θ‖^2 ∂ν) ≤ (C+C)^2 := by
  let x := axis t
  have hx : ‖x‖ ≤ 2 := by rw [show ‖x‖ = 1 from axis_unit t];norm_num
  have h₁ := hr.2 x
  have h₂ := hs.2 x
  rw [disk_eval hx] at h₁ h₂
  have ha := angular_mass (difference hu hv x)
  rw [angleMass] at ha
  have hn : (2:ℝ)*π ≠ 0 := by positivity
  have hmass := mul_right_cancel₀ hn ((div_eq_div_iff hn hn).mp ha)
  have hb (θ : ℝ) : boundary k u t θ - boundary k v t θ = (u-v) x θ := by
    simp only [boundary,sectionAt,one_smul,scatter,sub_sub_sub_cancel_right,Pi.sub_apply,x]
  simp_rw [hb]
  rw [hmass,Pi.sub_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) _

theorem near (hp : Observes F n k u) (hq : Observes F m k v)
    (hu : ∀ x, anglesOf u r x) (hv : ∀ x, anglesOf v s x)
    (hr : rowControl (diskRow 2 r) C) (hs : rowControl (diskRow 2 s) C) :
    nearError k u v ≤ Real.sqrt (2*π*(C+C)^2) := by
  letI := finite_arc
  have hi := hp.near_square hq
  unfold nearError
  apply Real.sqrt_le_sqrt
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ _t, (C+C)^2 ∂ν :=
      integral_mono hi.integral_prod_left (integrable_const _) (column hu hv hr hs k)
    _ = _ := by rw [← Helmholtz.Direct.Comparison.arc_mass,← integral_mul_const];simp

end Helmholtz.Main.Rows
end
