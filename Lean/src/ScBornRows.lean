import ScFieldDefect

/-!
Lemma 4.7, line 1138. Reverse the two physical media in
the outgoing problem. All columns are unnormalized, and
both occurrences of 2π cancel before using the cut estimate.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def outgoing (k : ℝ) (R : Resolvent) : Op := ((k:ℂ)^2) • R

def rowMatches (L : ℝ) (d : RowFamily) (X : Synthesis) : Prop :=
  ∀ g : CircleL2, ∀ᵐ x : Plane, ‖x‖ ≤ L → inner ℂ (d x) g = X g x

variable {n m : Medium} {u v : Total} {r s d : RowFamily}
variable {a L k A : ℝ} {R : Resolvent} {Q : Op} {X Y : Synthesis}

theorem difference_support (ho : ∀ x : Plane, a < ‖x‖ → m x = n x)
    (v : Total) (g : CircleL2) :
    tsupport (sourceWave n m v g) ⊆ Metric.closedBall (0:Plane) a := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  simp only [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  exact hx (by simp [sourceWave,Helmholtz.Concentration.LocalResolvent.errorSource,ho x h])

theorem outgoing_norm (hk : 0 < k) (hr : ‖R‖ ≤ A/k) (ha : 0 ≤ A) :
    ‖outgoing k R‖ ≤ A*k :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (resolvent_column hk hr)

theorem source_column
    (ho : ∀ x : Plane, L < ‖x‖ → m x = n x)
    (hr : ∀ x, ‖x‖ ≤ L → anglesOf u r x)
    (hx : Represents X (diskRow L r))
    (hq : spatial (fun x ↦ m x - n x) Q) (g : CircleL2) :
    ∀ᵐ x : Plane, (-((2*Real.pi:ℝ):ℂ)⁻¹ • Q (X g) : Signal) x =
      sourceWave m n u g x := by
  have hp : ((2*Real.pi:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  filter_upwards [Lp.coeFn_smul (-((2*Real.pi:ℝ):ℂ)⁻¹) (Q (X g)),hq (X g),hx g]
    with x hs hy he
  rw [hs,Pi.smul_apply,smul_eq_mul,hy,Complex.ofReal_sub]
  change _ = ((n x:ℂ)-(m x:ℂ))*synthesisValue u g x
  by_cases hb : ‖x‖ ≤ L
  · rw [he,disk_eval hb,angle_value (hr x hb)]
    field_simp [hp] <;> ring
  simp [ho x (lt_of_not_ge hb)]

/-- Smooth minus original equals +k² R_m q V_n, with q=m−n. -/
theorem smooth_resolvent (hk : 0 < k) (hL : a ≤ L)
    (hc : cutResolvent R m k a L) (hu : totalSolution n k u) (hv : totalSolution m k v)
    (ho : ∀ x : Plane, a < ‖x‖ → m x = n x)
    (hr : ∀ x, ‖x‖ ≤ L → anglesOf u r x)
    (hs : ∀ x, ‖x‖ ≤ L → anglesOf v s x)
    (hx : Represents X (diskRow L r))
    (hq : spatial (fun x ↦ m x - n x) Q) :
    rowMatches L (diskRow L s - diskRow L r) ((outgoing k R).comp (Q.comp X)) := by
  intro g
  let c : ℂ := ((2*Real.pi:ℝ):ℂ)
  let T := outgoing k R
  have hf := source_column (fun x hp ↦ ho x (hL.trans_lt hp)) hr hx hq g
  obtain ⟨hcont,hf',hr'⟩ := physical_difference hv hu g
  have h := resolvent_representation hk hc hcont
    (difference_support (fun x hp ↦ (ho x hp).symm) u g) hf hf' hr'
  change agreesOn (differenceWave v u g) (T (-c⁻¹ • Q (X g))) L at h
  rw [map_smul] at h
  filter_upwards [h,Lp.coeFn_smul (-c⁻¹) (T (Q (X g)))] with x h₁ h₂
  intro hb
  specialize h₁ hb
  rw [h₂,Pi.smul_apply,smul_eq_mul] at h₁
  rw [Pi.sub_apply,disk_eval hb,disk_eval hb,inner_sub_left,angle_value (hs x hb),
    angle_value (hr x hb)]
  change c * synthesisValue v g x - c * synthesisValue u g x = T (Q (X g)) x
  change -c⁻¹ * T (Q (X g)) x = synthesisValue u g x - synthesisValue v g x at h₁
  have hp : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  calc
    _ = -c*(synthesisValue u g x - synthesisValue v g x) := by ring
    _ = _ := by rw [← h₁]; field_simp [hp] <;> ring

#print axioms difference_support
#print axioms outgoing_norm
#print axioms source_column
#print axioms smooth_resolvent

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
