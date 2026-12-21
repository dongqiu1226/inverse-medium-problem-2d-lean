import Mathlib

/-!
Lemma 5.6. Classification C. A local regularity lemma for the divided
difference entering the one-dimensional Morse coordinate. No regularity
outside the chosen interval is required.
-/
noncomputable section
namespace Helmholtz.Simple.FiniteMorse
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

abbrev zone (R : ℝ) := Ioo (-R) R
abbrev unitSeg := Icc (0:ℝ) 1
abbrev halfSeg := Ioc (0:ℝ) 1

def avg (w h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in halfSeg, w t * h (t*x)

theorem avg_interval (w h : ℝ → ℝ) (x : ℝ) :
    avg w h x = ∫ t in (0:ℝ)..1, w t * h (t*x) :=
  (intervalIntegral.integral_of_le zero_le_one).symm

theorem inside {x R t : ℝ} (hx : x ∈ zone R) (ht : t ∈ unitSeg) :
    t*x ∈ zone R := by
  apply abs_lt.mp
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (abs_lt.mpr hx)

theorem local_bound {R x : ℝ} {h : ℝ → ℝ} (hc : ContinuousOn h (zone R))
    (hx : x ∈ zone R) :
    ∃ r B : ℝ, x ∈ zone r ∧ zone r ⊆ zone R ∧ ∀ y ∈ zone r, |h y| ≤ B := by
  obtain ⟨r,hr,hr'⟩ := exists_between (abs_lt.mpr hx)
  have hs : Icc (-r) r ⊆ zone R := by
    intro y hy
    exact ⟨(neg_lt_neg hr').trans_le hy.1,hy.2.trans_lt hr'⟩
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono hs)
  exact ⟨r,B,abs_lt.mp hr,Ioo_subset_Icc_self.trans hs,fun y hy =>
    by simpa only [Real.norm_eq_abs] using hB y (Ioo_subset_Icc_self hy)⟩

theorem avg_integrable {R x : ℝ} {w h : ℝ → ℝ} (hw : Continuous w)
    (hc : ContinuousOn h (zone R)) (hx : x ∈ zone R) :
    Integrable (fun t => w t * h (t*x)) (volume.restrict halfSeg) := by
  have hs : ContinuousOn (fun t => w t * h (t*x)) unitSeg :=
    hw.continuousOn.mul (hc.comp (continuous_id.mul continuous_const).continuousOn
      (fun _ ht => inside hx ht))
  exact (hs.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem weight_integrable {w : ℝ → ℝ} (hw : Continuous w) (B : ℝ) :
    Integrable (fun t => |w t| * B) (volume.restrict halfSeg) :=
  ((hw.abs.mul continuous_const).continuousOn.integrableOn_compact
    (show IsCompact unitSeg from isCompact_Icc)).mono_set Ioc_subset_Icc_self

theorem avg_cont {R : ℝ} {w h : ℝ → ℝ} (hw : Continuous w)
    (hc : ContinuousOn h (zone R)) : ContinuousOn (avg w h) (zone R) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  obtain ⟨r,B,hxr,hs,hB⟩ := local_bound hc hx
  unfold ContinuousAt avg
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |w t| * B) ?_ ?_
    (weight_integrable hw B) ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (avg_integrable hw hc hy).aestronglyMeasurable
  · filter_upwards [isOpen_Ioo.mem_nhds hxr] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _ (inside hy (Ioc_subset_Icc_self ht))) (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htx := inside hx (Ioc_subset_Icc_self ht)
    exact tendsto_const_nhds.mul
      ((hc.continuousAt (isOpen_Ioo.mem_nhds htx)).tendsto.comp
        ((continuous_const.mul continuous_id).tendsto x))

/-- One differentiation raises the power of the segment parameter.
The compact bound is selected on a smaller interval about x. -/
theorem avg_diff {R : ℝ} {w h k : ℝ → ℝ} (hw : Continuous w)
    (hc : ContinuousOn h (zone R)) (hk : ContinuousOn k (zone R))
    (hd : ∀ y ∈ zone R, HasDerivAt h (k y) y) {x : ℝ} (hx : x ∈ zone R) :
    HasDerivAt (avg w h) (avg (fun t => w t*t) k x) x := by
  obtain ⟨r,B,hxr,hs,hB⟩ := local_bound hk hx
  have hw' : Continuous (fun t => w t*t) := hw.mul continuous_id
  let F := fun y t : ℝ => w t * h (t*y)
  let G := fun y t : ℝ => (w t*t) * k (t*y)
  have hb : ∀ᵐ t ∂(volume.restrict halfSeg), ∀ y ∈ zone r, ‖G y t‖ ≤ |w t*t| * B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro y hy
    change ‖(w t*t) * k (t*y)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _ (inside hy (Ioc_subset_Icc_self ht))) (abs_nonneg _)
  have hf : ∀ᵐ t ∂(volume.restrict halfSeg), ∀ y ∈ zone r,
      HasDerivAt (fun s => F s t) (G y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro y hy
    have ht' := hs (inside hy (Ioc_subset_Icc_self ht))
    have ht₀ := (hd _ ht').comp y ((hasDerivAt_id' y).const_mul t)
    simpa [F,G,Function.comp_def,mul_assoc,mul_left_comm,mul_comm] using ht₀.const_mul (w t)
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict halfSeg) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (avg_integrable hw hc hy).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := volume.restrict halfSeg) (x₀ := x) (s := zone r)
    (bound := fun t => |w t*t| * B) (isOpen_Ioo.mem_nhds hxr) hm (avg_integrable hw hc hx)
    (avg_integrable hw' hk hx).aestronglyMeasurable hb (weight_integrable hw' B) hf).2

/-- Finite-order regularity with no endpoint loss from division by x². -/
theorem avg_regular {R : ℝ} (r : ℕ) :
    ∀ {w h : ℝ → ℝ}, Continuous w → ContDiffOn ℝ r h (zone R) →
      ContDiffOn ℝ r (avg w h) (zone R) := by
  induction r with
  | zero =>
    intro w h hw hh
    simpa [contDiffOn_zero] using avg_cont hw hh.continuousOn
  | succ r ih =>
    intro w h hw hh
    have hs : IsOpen (zone R) := isOpen_Ioo
    have h' : DifferentiableOn ℝ h (zone R) ∧ ContDiffOn ℝ r (deriv h) (zone R) := by
      simpa [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hs] using hh
    have hd (x : ℝ) (hx : x ∈ zone R) :
        HasDerivAt (avg w h) (avg (fun t => w t*t) (deriv h) x) x :=
      avg_diff hw hh.continuousOn h'.2.continuousOn
        (fun y hy => ((h'.1 y hy).differentiableAt (hs.mem_nhds hy)).hasDerivAt) hx
    have hdiff : DifferentiableOn ℝ (avg w h) (zone R) :=
      fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    have he : ContDiffOn ℝ r (deriv (avg w h)) (zone R) :=
      (ih (hw.mul continuous_id) h'.2).congr (fun x hx => (hd x hx).deriv)
    simpa [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hs] using And.intro hdiff he

#print axioms avg_interval
#print axioms inside
#print axioms local_bound
#print axioms avg_integrable
#print axioms weight_integrable
#print axioms avg_cont
#print axioms avg_diff
#print axioms avg_regular
end Helmholtz.Simple.FiniteMorse
end
