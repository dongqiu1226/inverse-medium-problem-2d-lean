import NextB1Energy

/-! Calibrate all admissible paths by a rounded distance. The radial
cutoff acts on the argument, and equals the identity on a neighborhood
of the whole closed comparison disk. No regularity of the raw distance
on its diagonal is required. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Simple.OpticalVariation (disk seg Admissible)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2650000

variable {b R δ : ℝ} {n : Medium} {x y : Plane}

def rounded (n : Medium) (x : Plane) (δ : ℝ) (y : Plane) :=
  Real.sqrt (energy n x y + δ^2)

theorem rounded_pos (n : Medium) (x y : Plane) (hδ : 0 < δ) :
    0 < energy n x y + δ^2 := by
  rw [← distance_sq]
  positivity

theorem SmoothDisk.rounded_regular (h : SmoothDisk n R) (hx : x ∈ ball (0:Plane) R)
    (hy : y ∈ ball (0:Plane) R) (hδ : 0 < δ) :
    ContDiffAt ℝ 1 (rounded n x δ) y := by
  have he := ((h.energy_smooth hx hy).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 3)).add
    (contDiffAt_const (c:=δ^2))
  exact (Real.contDiffAt_sqrt (rounded_pos n x y hδ).ne').comp y he

theorem rounded_ge (n : Medium) (x y : Plane) (δ : ℝ) :
    distance n x y ≤ rounded n x δ y := by
  apply Real.le_sqrt_of_sq_le
  rw [distance_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem SmoothDisk.rounded_derivative (h : SmoothDisk n R) (hx : x ∈ ball (0:Plane) R)
    (hy : y ∈ ball (0:Plane) R) (hδ : 0 < δ) (v : Plane) :
    fderiv ℝ (rounded n x δ) y v =
      2*n.n y*inner ℝ (link n x y 1).2 v / (2*rounded n x δ y) := by
  let Y := fun t : ℝ => y+t • v
  have hY : HasDerivAt Y v 0 := by simpa only [Y,one_smul] using
    (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)
  have h₀ : Y 0 = y := by simp [Y]
  have hd := ((h.energy_smooth hx hy).differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hY h₀.symm
  have hr := ((h.rounded_regular hx hy hδ).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hY h₀.symm
  have hp : 0 < energy n x (Y 0) + δ^2 := rounded_pos _ _ _ hδ
  have he := hr.unique ((hd.add_const (δ^2)).sqrt hp.ne')
  simpa only [Function.comp_apply,h₀,h.energy_deriv hx hy,rounded] using he

theorem SmoothDisk.rounded_bound (h : SmoothDisk n R) (hx : x ∈ ball (0:Plane) R)
    (hy : y ∈ ball (0:Plane) R) (hδ : 0 < δ) :
    ‖fderiv ℝ (rounded n x δ) y‖ ≤ Real.sqrt (n.n y) := by
  have hv := Flow.valid (p:=(x,y)) h.simple ⟨hx,hy⟩
  have hs := hv.speed 1
  rw [hv.stop] at hs
  have hp : 0 < rounded n x δ y := Real.sqrt_pos.mpr (rounded_pos n x y hδ)
  have hn := n.pos y
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  rw [h.rounded_derivative hx hy hδ,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_pos (by positivity : 0 < 2*n.n y),abs_of_pos (by positivity : 0 < 2*rounded n x δ y),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2*n.n y*(‖(link n x y 1).2‖*‖v‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = Real.sqrt (n.n y)*‖v‖*(2*distance n x y) := by
      rw [← hs]
      linear_combination -2 * ‖v‖ * ‖(link n x y 1).2‖ * Real.sq_sqrt hn.le
    _ ≤ _ := by gcongr; exact rounded_ge n x y δ

theorem retract_disk (hb : 0 < b) (hR : b < R) :
    ∃ f : Plane → Plane, ContDiff ℝ 1 f ∧ (∀ x, f x ∈ ball (0:Plane) R) ∧
      ∀ x ∈ disk b, f =ᶠ[𝓝 x] id := by
  let χ : ContDiffBump (0:Plane) := ⟨(b+R)/2,R,by linarith,by linarith⟩
  refine ⟨fun x => χ x • x,χ.contDiff.smul contDiff_id,?_,?_⟩
  · intro x
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge ‖x‖ R with hx|hx
    · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt hx
    rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx),zero_mul]
    exact hb.trans hR
  intro x hx
  have hu : ‖x‖ < χ.rIn := by
    change ‖x‖ < (b+R)/2
    linarith [mem_closedBall_zero_iff.mp hx]
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hu)] with y hy
  rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy.le),one_smul]
  rfl

theorem SmoothDisk.calibration (h : SmoothDisk n R) (hb : 0 < b) (hR : b < R)
    (hx : x ∈ disk b) (hy : y ∈ disk b) :
    Calibration b n x y (distance n x y) := by
  intro δ hδ
  obtain ⟨f,hf,hu,he⟩ := retract_disk hb hR
  have hx' := closedBall_subset_ball hR hx
  refine ⟨rounded n x δ ∘ f,contDiff_iff_contDiffAt.mpr
    (fun z => (h.rounded_regular hx' (hu z) hδ).comp z hf.contDiffAt),?_,?_⟩
  · intro z hz
    have he' : rounded n x δ ∘ f =ᶠ[𝓝 z] rounded n x δ :=
      (he z hz).mono fun _ hw => congrArg (rounded n x δ) hw
    rw [he'.fderiv_eq]
    exact h.rounded_bound hx' (closedBall_subset_ball hR hz) hδ
  have hsame : rounded n x δ x = δ := by
    rw [rounded,← distance_sq,same_point (Flow.valid (p:=(x,x)) h.simple ⟨hx',hx'⟩)]
    simp [Real.sqrt_sq hδ.le]
  rw [Function.comp_apply,Function.comp_apply,(he x hx).eq_of_nhds,
    (he y hy).eq_of_nhds,id_eq,id_eq,hsame,sub_add_cancel]
  exact rounded_ge _ _ _ _

theorem SmoothDisk.minimum (h : SmoothDisk n R) (hb : 1 ≤ b) (hR : b < R)
    (hx : x ∈ disk b) (hy : y ∈ disk b) :
    OpticalVariation.distance b x y n.n = distance n x y := by
  have hv : ValidPair n b x y :=
    ⟨smaller h.simple hb hR.le,mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hy⟩
  have ha : Admissible b x y (Boundary.path n x y) :=
    ⟨hv.c1.contDiffOn,hv.start,hv.stop,fun _ ht => mem_closedBall_zero_iff.mpr (hv.inside ht)⟩
  exact (h.calibration (zero_lt_one.trans_le hb) hR hx hy).minimum ha
    ((length_identity n hv.c1).trans hv.length)

#print axioms SmoothDisk.calibration
#print axioms SmoothDisk.minimum
end Helmholtz.Simple.Upper.Incoming.Boundary
end
