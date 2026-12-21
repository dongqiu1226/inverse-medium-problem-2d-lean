import PhaseLift

/-!
Lemma 5.4. Integration on the original continuous endpoint square.
It suffices to sample to the right of the base point on each axis, even
near the seam, since periodicity controls the doubled square exactly.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def boxMass (L : ℝ) (G : Phase) : ℝ :=
  ∫ x in (0:ℝ)..L, ∫ y in (0:ℝ)..L, G x y

theorem joint_left {G : Phase} (hc : Joint G) (x : ℝ) : Continuous (G x) :=
  hc.comp (continuous_const.prodMk continuous_id)

theorem joint_outer {G : Phase} (hc : Joint G) {L : ℝ} (hL : 0 ≤ L) :
    Continuous (fun x => ∫ y in (0:ℝ)..L, G x y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (x-1) (x+1) ×ˢ Icc (0:ℝ) L)).exists_bound_of_continuousOn hc.continuousOn
  have hint : IntegrableOn (fun _ : ℝ => C) (Ioc (0:ℝ) L) volume :=
    (continuousOn_const.integrableOn_compact
      (show IsCompact (Icc (0:ℝ) L) from isCompact_Icc)).mono_set Ioc_subset_Icc_self
  simp_rw [intervalIntegral.integral_of_le hL]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ hint ?_
  · filter_upwards with a
    exact (joint_left hc a).aestronglyMeasurable
  · have hh : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hh] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hC (a,y) ⟨ha,Ioc_subset_Icc_self hy⟩
  · filter_upwards with y
    exact (((hc.comp (continuous_id.prodMk continuous_const)) :
      Continuous (fun a => G a y)).tendsto x)

theorem box_add {G H : Phase} (hg : Joint G) (hh : Joint H)
    {L : ℝ} (hL : 0 ≤ L) :
    boxMass L (fun x y => G x y + H x y) = boxMass L G + boxMass L H := by
  unfold boxMass
  have he (x : ℝ) : (∫ y in (0:ℝ)..L, G x y + H x y) =
      (∫ y in (0:ℝ)..L, G x y) + ∫ y in (0:ℝ)..L, H x y :=
    intervalIntegral.integral_add ((joint_left hg x).intervalIntegrable 0 L)
      ((joint_left hh x).intervalIntegrable 0 L)
  simp_rw [he]
  exact intervalIntegral.integral_add ((joint_outer hg hL).intervalIntegrable 0 L)
    ((joint_outer hh hL).intervalIntegrable 0 L)

theorem box_bound {G : Phase} (hg : Joint G) {L : ℝ} (hL : 0 ≤ L)
    (hh : ∀ x ∈ Icc (0:ℝ) L, ∀ y ∈ Icc (0:ℝ) L, 1 ≤ 3844 * G x y) :
    L^2 ≤ 3844 * boxMass L G := by
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) L) :
      L ≤ 3844 * ∫ y in (0:ℝ)..L, G x y := by
    rw [← intervalIntegral.integral_const_mul]
    simpa using intervalIntegral.integral_mono_on (μ := volume) hL intervalIntegrable_const
      (((joint_left hg x).intervalIntegrable 0 L).const_mul 3844) (hh x hx)
  unfold boxMass
  rw [← intervalIntegral.integral_const_mul]
  simpa [pow_two] using intervalIntegral.integral_mono_on (μ := volume) hL intervalIntegrable_const
    (((joint_outer hg hL).intervalIntegrable 0 L).const_mul 3844) h

theorem stretch_integral {g : ℝ → ℝ} (hc : Continuous g)
    (hp : ∀ x, 0 ≤ g x) {x c r L : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (hxr : x+c*r ≤ L) (h₁ : 1 ≤ c) :
    (∫ s in (0:ℝ)..r, g (x+c*s)) ≤ ∫ s in (0:ℝ)..L, g s := by
  have hc' : 0 < c := zero_lt_one.trans_le h₁
  have hxr' : x ≤ x+c*r := le_add_of_nonneg_right (mul_nonneg hc'.le hr)
  have he : (∫ s in (0:ℝ)..r, g (x+c*s)) =
      c⁻¹ * ∫ s in x..x+c*r, g s := by
    rw [intervalIntegral.integral_comp_mul_left (fun s => g (x+s)) hc'.ne',
      intervalIntegral.integral_comp_add_left,mul_zero,add_zero,smul_eq_mul]
  rw [he]
  refine (mul_le_of_le_one_left
    (intervalIntegral.integral_nonneg_of_forall (μ := volume) hxr' hp)
    (inv_le_one_of_one_le₀ h₁)).trans ?_
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (x+c*r))
  have h₃ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (x+c*r)) (hc.intervalIntegrable (x+c*r) L)
  linarith only [h₂,h₃,intervalIntegral.integral_nonneg_of_forall (μ := volume) hx hp,
    intervalIntegral.integral_nonneg_of_forall (μ := volume) hxr hp]

def stretch (G : Phase) (x y c u v : ℝ) := G (x+c*u) (y+c*v)

theorem stretch_joint {G : Phase} (hc : Joint G) (x y c : ℝ) :
    Joint (stretch G x y c) := by
  have h : Continuous (fun p : ℝ × ℝ => (x+c*p.1,y+c*p.2)) := by fun_prop
  exact hc.comp h

theorem stretch_box {G : Phase} (hg : Joint G) (hp : ∀ x y, 0 ≤ G x y)
    {x y c r L : ℝ} (hr : 0 ≤ r) (hx : x ∈ Icc (0:ℝ) L)
    (hy : y ∈ Icc (0:ℝ) L) (hc : 1 ≤ c) (hs : c*r ≤ L) :
    boxMass r (stretch G x y c) ≤ boxMass (2*L) G := by
  have hL : 0 ≤ 2*L := by linarith [hx.1,hx.2]
  have hct := joint_outer hg hL
  unfold boxMass
  refine le_trans ?_ (stretch_integral hct (fun a =>
    intervalIntegral.integral_nonneg_of_forall hL (hp a)) hr hx.1
      (show x+c*r ≤ 2*L by linarith [hx.2]) hc)
  refine intervalIntegral.integral_mono_on hr
    ((joint_outer (stretch_joint hg x y c) hr).intervalIntegrable 0 r)
    ((hct.comp (show Continuous (fun u => x+c*u) by fun_prop)).intervalIntegrable 0 r) ?_
  intro u _
  exact stretch_integral (joint_left hg (x+c*u)) (hp _) hr hy.1
    (by linarith [hy.2]) hc

theorem periodic_twice {g : ℝ → ℝ} {L : ℝ} (hc : Continuous g)
    (hp : Function.Periodic g L) :
    (∫ s in (0:ℝ)..2*L, g s) = 2 * (∫ s in (0:ℝ)..L, g s) := by
  have he : (∫ s in L..2*L, g s) = ∫ s in (0:ℝ)..L, g s := by
    have h : (fun s => g (L+s)) = g := funext fun s => by rw [add_comm L s]; exact hp s
    calc
      _ = ∫ s in (0:ℝ)..L, g (L+s) := by
        rw [intervalIntegral.integral_comp_add_left,add_zero,two_mul]
      _ = _ := by rw [h]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 L) (hc.intervalIntegrable L (2*L)),he,two_mul]

theorem periodic_box {G : Phase} (hg : Joint G) {L : ℝ} (hl : 0 ≤ L)
    (hx : ∀ y, Function.Periodic (fun x => G x y) L)
    (hy : ∀ x, Function.Periodic (G x) L) :
    boxMass (2*L) G = 4 * boxMass L G := by
  have hp : Function.Periodic (fun x => ∫ y in (0:ℝ)..L, G x y) L := by
    intro x
    apply intervalIntegral.integral_congr
    exact fun s _ => hx s x
  unfold boxMass
  simp_rw [fun x => periodic_twice (joint_left hg x) (hy x)]
  rw [intervalIntegral.integral_const_mul,periodic_twice (joint_outer hg hl) hp]
  ring

#print axioms joint_left
#print axioms joint_outer
#print axioms box_add
#print axioms box_bound
#print axioms stretch_integral
#print axioms stretch_joint
#print axioms stretch_box
#print axioms periodic_twice
#print axioms periodic_box
end Helmholtz.Simple.PhaseLift
end
