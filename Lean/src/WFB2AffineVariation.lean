import WFB2GapExtension

/-! Lemma 5.5, lines 1678–1684. Recover the true C² distance
difference from the off-diagonal initial velocities of affinely
parametrized minimizing rays. No derivative of distance is supplied. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Simple
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open Helmholtz.Simple.OpticalComparison (speed length travel gap Minimizing Allowed point Joint)
variable {b s r : ℝ} {a : Medium} {γ : OpticalComparison.Rays}

/-- Constant optical speed in the affine parameter, including the endpoints. -/
def FixedSpeed (a : Medium) (γ : OpticalComparison.Rays) : Prop :=
  ∀ s r, ∀ u ∈ Icc (0:ℝ) 1,
    speed a (γ s r u) * ‖deriv (γ s r) u‖ = ‖deriv (γ s r) 0‖

theorem travel_initial (h : FixedSpeed a γ) (s r : ℝ) :
    travel a γ s r = ‖deriv (γ s r) 0‖ := by
  unfold travel length
  trans ∫ _ in (0:ℝ)..1, ‖deriv (γ s r) 0‖
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact h s r u hu
  simp

theorem initial_ne_zero (ha : Minimizing b a γ) (h : FixedSpeed a γ)
    (he : OpticalComparison.point b s ≠ OpticalComparison.point b r) : deriv (γ s r) 0 ≠ 0 := by
  intro hz
  have hl : travel a γ s r ≤ 0 := by rw [travel_initial h,hz,norm_zero]
  have hc := (ha s r).1
  have ht := zero_path hc.1 hl (right_mem_Icc.mpr zero_le_one)
  rw [hc.2.1,hc.2.2.1] at ht
  exact he ht.symm

def launchVelocity (η : ℝ → OpticalComparison.Rays) (z : ArcPair × ℝ) :=
  deriv (η z.2 z.1.1 z.1.2) 0

def varyingLength (d : ℝ → Medium) (η : ℝ → OpticalComparison.Rays) (z : ArcPair × ℝ) :=
  travel (d z.2) (η z.2) z.1.1 z.1.2

variable {d : ℝ → Medium} {η : ℝ → OpticalComparison.Rays}
def SmoothLaunch (b : ℝ) (d : ℝ → Medium) (η : ℝ → OpticalComparison.Rays) :=
  ∀ᶠ t in 𝓝 (0:ℝ), Minimizing b (d t) (η t) ∧ FixedSpeed (d t) (η t) ∧
    ∀ z : ArcPair, OpticalComparison.point b z.1 ≠ OpticalComparison.point b z.2 →
      ContDiffAt ℝ 2 (launchVelocity η) (z,t)

theorem varying_length_regular (h : SmoothLaunch b d η) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z : ArcPair, OpticalComparison.point b z.1 ≠ OpticalComparison.point b z.2 →
      ContDiffAt ℝ 2 (varyingLength d η) (z,t) := by
  unfold SmoothLaunch at h
  filter_upwards [h,h.eventually_nhds] with t ht hnear
  intro z hz
  have hn : launchVelocity η (z,t) ≠ 0 := initial_ne_zero ht.1 ht.2.1 hz
  apply ((ht.2.2 z hz).norm ℝ hn).congr_of_eventuallyEq
  have hs : Tendsto (fun x : ArcPair × ℝ => x.2) (𝓝 (z,t)) (𝓝 t) :=
    continuous_snd.continuousAt
  filter_upwards [hs.eventually hnear] with x hx
  exact travel_initial hx.2.1 _ _

theorem gap_from_launch (hb : 1 < b) (ha : Minimizing b a γ) (hj : Joint γ)
    (h₀ : d 0 = a) (h : SmoothLaunch b d η) :
    ∃ L : ArcPair × ℝ → ℝ, ContDiff ℝ 2 L ∧ (∀ z, L (z,0) = 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ s r, gap (d t) a (η t) γ s r = L ((s,r),t) := by
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), Minimizing b (d t) (η t) := h.mono fun _ hh => hh.1
  have he (z : ArcPair) : varyingLength d η (z,0) = travel a γ z.1 z.2 := by
    have hmin := hm.self_of_nhds
    rw [h₀] at hmin
    rw [varyingLength,h₀]
    exact le_antisymm ((hmin _ _).2 _ (ha _ _).1) ((ha _ _).2 _ (hmin _ _).1)
  refine extend_physical_gap hb ha hj (fun z => sub_eq_zero.mpr (he z)) ?_
  have hr := varying_length_regular h
  filter_upwards [hm,hr] with t ht hr'
  refine ⟨ht,?_⟩
  intro z hz
  let R := fun x : ArcPair × ℝ => (x.1,(0:ℝ))
  have hR : ContDiff ℝ 2 R := contDiff_fst.prodMk contDiff_const
  have hbase : ContDiffAt ℝ 2 (varyingLength d η ∘ R) (z,t) :=
    (hr.self_of_nhds z hz).comp (z,t) hR.contDiffAt
  apply ((hr' z hz).sub hbase).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => congrArg (varyingLength d η x - ·) (he x.1).symm

#print axioms travel_initial
#print axioms initial_ne_zero
#print axioms varying_length_regular
#print axioms gap_from_launch
end Helmholtz.Interfaces.RayForms
end
