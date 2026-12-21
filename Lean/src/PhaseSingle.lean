import PhaseBox

/-!
Lemma 5.4. All thresholds are explicit. At a fixed frequency no
averaging over frequencies is used. The condition M(2r)^5 ≤ 1/2 is
compatible with r of size M^(-1/5). Integration is over the actual
continuous period square. Classification C.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def discrepancy (p : Phase) : Phase := fun x y => gap (p x y)^2

theorem discrepancy_cont {p : Phase} (hc : Joint p) : Joint (discrepancy p) :=
  (gap_continuous.comp hc).pow 2

theorem sum_joint {G H : Phase} (hg : Joint G) (hh : Joint H) :
    Joint (fun x y => G x y + H x y) := hg.add hh

def five (G : Phase) (x y : ℝ) : Phase :=
  fun u v => stretch G x y 1 u v + stretch G x y 2 u v + stretch G x y 3 u v +
    stretch G x y 4 u v + stretch G x y 5 u v

theorem five_joint {G : Phase} (hg : Joint G) (x y : ℝ) : Joint (five G x y) := by
  have h := stretch_joint hg x y
  exact sum_joint (sum_joint (sum_joint (sum_joint (h 1) (h 2)) (h 3)) (h 4)) (h 5)

theorem five_bound {G : Phase} (hg : Joint G) (hp : ∀ x y, 0 ≤ G x y)
    {x y r L : ℝ} (hr : 0 ≤ r) (hx : x ∈ Icc (0:ℝ) L)
    (hy : y ∈ Icc (0:ℝ) L) (hs : 5*r ≤ L) :
    boxMass r (five G x y) ≤ 5 * boxMass (2*L) G := by
  have h := stretch_joint hg x y
  have h₁ := sum_joint (h 1) (h 2)
  have h₂ := sum_joint h₁ (h 3)
  have h₃ := sum_joint h₂ (h 4)
  have hbd (c : ℝ) (hlo : 1 ≤ c) (hhi : c ≤ 5) :=
    stretch_box hg hp hr hx hy hlo ((mul_le_mul_of_nonneg_right hhi hr).trans hs)
  unfold five
  rw [box_add h₃ (h 5) hr,box_add h₂ (h 4) hr,box_add h₁ (h 3) hr,
    box_add (h 1) (h 2) hr]
  linarith only [hbd 1 le_rfl (by norm_num),hbd 2 (by norm_num) (by norm_num),
    hbd 3 (by norm_num) (by norm_num),hbd 4 (by norm_num) (by norm_num),
    hbd 5 (by norm_num) le_rfl]

theorem single_frequency {p : Phase} {M L r : ℝ} (hc : Joint p)
    (hpx : ∀ y, Function.Periodic (fun x => p x y) L)
    (hpy : ∀ x, Function.Periodic (p x) L)
    (hz : ∀ y ∈ Icc (0:ℝ) L, p y y = 0)
    (hd : Directional p L M) (hm : 0 ≤ M)
    (hr : 0 < r) (hs : 5*r ≤ L) (hr₅ : M*(2*r)^5 ≤ 1/2)
    (he : 76880 * boxMass L (discrepancy p) < r^2) :
    ∀ x ∈ Icc (0:ℝ) L, ∀ y ∈ Icc (0:ℝ) L,
      |p x y| < π ∧ (2/π)*|p x y| ≤ gap (p x y) := by
  have ha := discrepancy_cont hc
  have hL : 0 ≤ L := by linarith
  have h₂ : boxMass (2*L) (discrepancy p) = 4 * boxMass L (discrepancy p) :=
    periodic_box ha hL (fun y x => by simp only [discrepancy,hpx y x])
      (fun x y => by simp only [discrepancy,hpy x y])
  suffices hh : ∀ x ∈ Icc (0:ℝ) L, ∀ y ∈ Icc (0:ℝ) L, gap (p x y) < 1 by
    exact fun _ hx _ hy => lift_box hc hz hh hx hy
  intro x hx y hy
  by_contra! hh
  have h₁ := five_bound ha (fun _ _ => sq_nonneg _) hr.le hx hy hs
  have h₀ := box_bound (five_joint ha x y) hr.le (by
    intro u hu v hv
    exact scaled_samples hd hm hr₅ hx hy hh
      (u := u) (v := v) (by rw [abs_of_nonneg hu.1] <;> exact hu.2)
      (by rw [abs_of_nonneg hv.1] <;> exact hv.2))
  linarith only [he,h₀,h₁,h₂]

theorem box_mono {G H : Phase} {L : ℝ} (hg : Joint G) (hh : Joint H) (hl : 0 ≤ L)
    (hm : ∀ x ∈ Icc (0:ℝ) L, ∀ y ∈ Icc (0:ℝ) L, G x y ≤ H x y) :
    boxMass L G ≤ boxMass L H := by
  exact intervalIntegral.integral_mono_on hl ((joint_outer hg hl).intervalIntegrable 0 L)
    ((joint_outer hh hl).intervalIntegrable 0 L) (fun x hx =>
      intervalIntegral.integral_mono_on hl ((joint_left hg x).intervalIntegrable 0 L)
        ((joint_left hh x).intervalIntegrable 0 L) (hm x hx))

theorem lifted_energy {p : Phase} {L : ℝ} (hc : Joint p) (hL : 0 ≤ L)
    (hh : ∀ x ∈ Icc (0:ℝ) L, ∀ y ∈ Icc (0:ℝ) L,
      |p x y| < π ∧ (2/π)*|p x y| ≤ gap (p x y)) :
    (2/π)^2 * boxMass L (fun x y => p x y ^ 2) ≤ boxMass L (discrepancy p) := by
  let G : Phase := fun x y => (2/π)^2 * p x y ^ 2
  have hg : Joint G := continuous_const.mul (hc.pow 2)
  have he : boxMass L G = (2/π)^2 * boxMass L (fun x y => p x y ^ 2) := by
    unfold boxMass G
    simp_rw [intervalIntegral.integral_const_mul]
  rw [← he]
  refine box_mono hg (discrepancy_cont hc) hL ?_
  intro x hx y hy
  have h := pow_le_pow_left₀ (by positivity) (hh x hx y hy).2 2
  rw [mul_pow,sq_abs] at h
  exact h

#print axioms discrepancy_cont
#print axioms sum_joint
#print axioms five_joint
#print axioms five_bound
#print axioms single_frequency
#print axioms box_mono
#print axioms lifted_energy
end Helmholtz.Simple.PhaseLift
end
