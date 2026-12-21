import PhaseInterpolation

/-!
Lemma 5.4. Scale the actual endpoint gap before applying the integer
difference argument. All constants are independent of the frequency
k, of the endpoint pair, and of the later interpolation step h.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def scaled (k : ℝ) (p : Phase) : Phase := fun x y => k * p x y

theorem jet_scale {B : ℝ} {f : ℝ → ℝ} (h : Jet f B) (a : ℝ) :
    Jet (fun t => a*f t) (|a| * B) := by
  obtain ⟨g,h,j,k,hg,hh,hj,hk,hl⟩ := h
  refine ⟨fun t => a*g t,fun t => a*h t,fun t => a*j t,fun t => a*k t,
    fun t => (hg t).const_mul a,fun t => (hh t).const_mul a,
    fun t => (hj t).const_mul a,fun t => (hk t).const_mul a,?_⟩
  intro t
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hl t) (abs_nonneg _)

theorem directional_scale {p : Phase} {M L : ℝ} (hd : Directional p L M) (k : ℝ) :
    Directional (scaled k p) L (|k| * M) := by
  intro x hx y hy u v
  rw [mul_assoc]
  exact jet_scale (hd _ hx _ hy u v) k

theorem gap_energy {p : Phase} {M L r k : ℝ} (hc : Regular p M)
    (hpx : ∀ y, Function.Periodic (fun x => p x y) L)
    (hpy : ∀ x, Function.Periodic (p x) L)
    (hz : ∀ y ∈ Icc (0:ℝ) L, p y y = 0)
    (hm : 0 ≤ M) (hr : 0 < r) (hs : 5*r ≤ L) (hr₅ : |k| * M*(2*r)^5 ≤ 1/2)
    (he : 76880 * boxMass L (discrepancy (scaled k p)) < r^2) :
    (2*k/π)^2 * energy L p ≤ boxMass L (discrepancy (scaled k p)) := by
  have hL : 0 ≤ L := by linarith
  have h₀ : Joint (scaled k p) := continuous_const.mul hc.1.continuous
  have hx : ∀ y, Function.Periodic (fun x => scaled k p x y) L :=
    fun y x => congrArg (fun a => k*a) (hpx y x)
  have hy : ∀ x, Function.Periodic (scaled k p x) L :=
    fun x y => congrArg (fun a => k*a) (hpy x y)
  have hdiag : ∀ y ∈ Icc (0:ℝ) L, scaled k p y y = 0 := fun y hy' => by
    simp [scaled,hz y hy']
  have hd := directional_scale (directional_of_regular hm hc L) k
  have hl := single_frequency h₀ hx hy hdiag hd (by positivity) hr hs hr₅ he
  have hi := lifted_energy h₀ hL hl
  have eq : (fun x y => scaled k p x y ^ 2) = fun x y => k^2*p x y^2 :=
    funext fun _ => funext fun _ => mul_pow _ _ _
  rw [eq,box_scale (fun x y => p x y ^ 2)] at hi
  unfold energy
  convert hi using 1
  <;> ring

theorem scaled_interpolation {p : Phase} {M L r k : ℝ} (hc : Regular p M)
    (hpx : ∀ y, Function.Periodic (fun x => p x y) L)
    (hpy : ∀ x, Function.Periodic (p x) L)
    (hz : ∀ y ∈ Icc (0:ℝ) L, p y y = 0)
    (hm : 0 ≤ M) (hr : 0 < r) (hs : 5*r ≤ L) (hr₅ : |k| * M*(2*r)^5 ≤ 1/2)
    (he : 76880 * boxMass L (discrepancy (scaled k p)) < r^2)
    {h : ℝ} (hh : 0 ≤ h) :
    (2*k/π)^2 * ((12*h)^2 * energy L (tangent p)) ≤
      1040 * boxMass L (discrepancy (scaled k p)) +
      (2*k/π)^2 * (12800*L^2*M^2*h^10) := by
  have hg := gap_energy hc hpx hpy hz hm hr hs hr₅ he
  have hi := interpolation (by linarith : 0 ≤ L) hc hm hpx hh
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg (2*k/π))).trans ?_
  rw [mul_add,mul_left_comm _ (1040:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num)) le_rfl

#print axioms jet_scale
#print axioms directional_scale
#print axioms gap_energy
#print axioms scaled_interpolation
end Helmholtz.Simple.PhaseLift
end
