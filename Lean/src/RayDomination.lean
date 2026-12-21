import RayTruncation

/-!
Lemma 5.7, transfer of pointwise estimates away from the diagonal.
The quantity compared with the oriented pair sum is 2/j. The extra 2
in the definition of defect only averages the two kernel orientations.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real

def OffDiag (H K : Kernel) (A : ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → |H x y| ≤ A * |K x y|

def defect (H K : Kernel) (a : ℝ) : Kernel :=
  fun x y => (H x y + H y x)/2 - a * K x y

theorem defect_meas {H K : Kernel} (a : ℝ) (hh : Measurable (Function.uncurry H))
    (hk : Measurable (Function.uncurry K)) : Measurable (Function.uncurry (defect H K a)) :=
  ((hh.add (hh.comp measurable_swap)).div_const 2).sub (measurable_const.mul hk)

theorem rows_dominate {K H : Kernel} {A B : ℝ} (hr : Rows K B)
    (hh : Measurable (Function.uncurry H)) (ha : 0 ≤ A) (h : OffDiag H K A) :
    Rows H (A*B) := by
  filter_upwards [hr,ae_restrict_mem measurableSet_ball] with x hx hD
  have hm : Measurable (H x) := hh.comp (measurable_const.prodMk measurable_id)
  have hn : ∀ᵐ y ∂volume, x ≠ y := by
    rw [ae_iff]
    simp
  have hb : ∀ᵐ y ∂area, |H x y| ≤ A * |K x y| := by
    filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem measurableSet_ball] with y hxy hy
    exact h x hD y hy hxy
  have hi : Integrable (H x) area :=
    (hx.1.abs.const_mul A).mono' hm.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hi,(integral_mono_ae hi.abs (hx.1.abs.const_mul A) hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hx.2 ha

theorem schur_dominate {K H : Kernel} {A B : ℝ} (hk : Schur K B)
    (hh : Measurable (Function.uncurry H)) (ha : 0 ≤ A) (h : OffDiag H K A) :
    Schur H (A*B) := by
  refine ⟨mul_nonneg ha hk.1,hh,rows_dominate hk.2.2.1 hh ha h,
    rows_dominate hk.2.2.2 (hh.comp measurable_swap) ha ?_⟩
  intro x hx y hy hxy
  exact h y hy x hx hxy.symm

theorem polar_schur {n : Medium} {u : Rays} {τ : ExitTimes} {Q : Entry} {P : Center}
    {j : Kernel} (hl : PolarLaw n u τ Q P j)
    (hj : Measurable (Function.uncurry j)) (hp : Through n τ Q P)
    (hs : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → j x y = j y x)
    {M T : ℝ} (hm : 0 ≤ M) (hn : ∀ y ∈ D, (n.n y)⁻¹ ≤ M)
    (ht : ∀ᵐ x ∂area, ∀ᵐ θ ∂circle, τ n (Q x θ) ≤ T) :
    Schur (normal j) (rowConstant M T) := by
  have hrow := polar_rows hl hj hp hm hn ht
  have hmj : Measurable (Function.uncurry (normal j)) := measurable_const.div hj
  refine ⟨rowConstant_nonneg hm T,hmj,hrow,?_⟩
  have hh : OffDiag (flipK (normal j)) (normal j) 1 := by
    intro x hx y hy hxy
    simp only [flipK,normal,hs x hx y hy hxy,one_mul,le_refl]
  simpa only [one_mul] using rows_dominate (H := flipK (normal j)) hrow (hmj.comp measurable_swap) zero_le_one hh

theorem geometric_error {S : Set Medium} {n : Medium} (hn : n ∈ S)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hrep : RayRepresentation S b u τ J) {Q : Entry} {P : Center}
    (hq : PullbackNull b Q) (hp : Through n τ Q P) (hs : Santalo n b u τ Q)
    {j : Kernel} (hl : PolarLaw n u τ Q P j)
    (hj : Measurable (Function.uncurry j))
    (hsym : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → j x y = j y x)
    {M T : ℝ} (hm : 0 ≤ M) (hnm : ∀ y ∈ D, (n.n y)⁻¹ ≤ M)
    (ht : ∀ᵐ x ∂area, ∀ᵐ θ ∂circle, τ n (Q x θ) ≤ T)
    {H : Kernel} (hh : Measurable (Function.uncurry H))
    {A a ε : ℝ} (hA : 0 ≤ A) (he : 0 ≤ ε)
    (hsize : OffDiag H (normal j) A)
    (herr : OffDiag (defect H (normal j) a) (normal j) ε)
    {v : Contrast} (hv : Supported v) :
    |form H v - a * ‖J n v‖^2| ≤ ε * rowConstant M T * ‖v‖^2 := by
  have hk := polar_schur hl hj hp hsym hm hnm ht
  have hpair := geometric_pair hn hrep hq hp hs hl hj hk hv hv
  rw [real_inner_self_eq_norm_sq] at hpair
  have hi := (schur_form (schur_dominate hk hh hA hsize) v).1
  have hk' := schur_dominate hk (defect_meas a hh hk.2.1) he herr
  rw [hpair]
  refine form_comparison hk hk' v hi ?_
  filter_upwards with p
  unfold defect
  ring

#print axioms defect_meas
#print axioms rows_dominate
#print axioms schur_dominate
#print axioms polar_schur
#print axioms geometric_error
end Helmholtz.Interfaces.RayForms
end
