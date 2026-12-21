import CoWKBBoundary

/-! Paper 1492–1493 and 1540. Volume and boundary observation have
different rates. Here no trace loss occurs in the squared volume norm. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.ContinuousBand
open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

abbrev InteriorSignal := Plane → ℝ → ℂ
abbrev InteriorPhase := Plane → ℝ → ℝ

def bulkR (k : ℝ) (τ a b : InteriorPhase) (W : InteriorSignal) (p : Plane × ℝ) :=
  W p.1 p.2 - wkb k (τ p.1 p.2) (a p.1 p.2) (b p.1 p.2)

def sources (r : ℝ) := edgeMeasure (arcLength r)
def receivers := volume.restrict (ball (0:Plane) 1)
def volumeCost (r A D : ℝ) := uniformCost receivers (sources r) A D

variable {k r l P A D B : ℝ} {τ a b c : InteriorPhase} {W : InteriorSignal}
    {u : ℝ → Wave}

theorem volume_remainder (hk : 1 ≤ k) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hi : diskInequalities l r P)
    (hu : ∀ᵐ t ∂sources r, Continuous (u t) ∧ scaledH2 l (1/k) (u t) (A/(k*Real.sqrt k)))
    (hr : AEStronglyMeasurable (bulkR k τ a b W) (receivers.prod (sources r)))
    (hb : ∀ x ∈ ball (0:Plane) 1, ∀ t : ℝ, |c x t-b x t| ≤ D*(Real.sqrt k)⁻¹)
    (hW : ∀ x ∈ ball (0:Plane) 1, ∀ t : ℝ, W x t =
      wkb k (τ x t) (a x t) (c x t) - u t x) :
    squareBound (receivers.prod (sources r)) (bulkR k τ a b W)
      (volumeCost r A D/(k*Real.sqrt k)) := by
  letI : IsFiniteMeasure (sources r) :=
    ⟨by simp [sources,edgeMeasure,Measure.restrict_apply,Real.volume_Ioc]⟩
  letI : IsFiniteMeasure receivers :=
    ⟨by simpa [receivers] using (measure_ball_lt_top (μ:=volume) (0:Plane) 1)⟩
  have hk' : 0 < k := by linarith
  have hs := Real.sqrt_pos.mpr hk'
  let v := fun z : Plane × ℝ ↦ u z.2 z.1
  have hv : ∀ᵐ t ∂sources r, squareBound receivers (fun z ↦ v (z,t)) (A/(k*Real.sqrt k)) := by
    filter_upwards [hu] with t ht
    exact (scale_trace hi hk ha ht.1 ht.2).2.1
  let E := ball (0:Plane) 1 ×ˢ (Set.univ : Set ℝ)
  have he : MeasurableSet E := measurableSet_ball.prod MeasurableSet.univ
  have hm : (receivers.prod (sources r)).restrict E = receivers.prod (sources r) := by
    unfold E receivers
    rw [← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict
      measurableSet_ball,inter_self]
  rw [← hm]
  apply integrated_rate (v:=v) (mul_pos hk' hs) he hr hv hd
  rintro ⟨x,t⟩ ⟨hx,_⟩
  change ‖W x t - wkb k (τ x t) (a x t) (b x t)‖ ≤ ‖u t x‖ + _
  rw [hW x hx t,sub_right_comm]
  exact (norm_sub_le _ _).trans (by
    rw [add_comm]
    exact add_le_add le_rfl (restore_order hk' (hb x hx t)))

theorem interior_amplitude (hk : 1 ≤ k) (ha : 0 ≤ A) (hp : 0 ≤ P)
    (hi : diskInequalities l r P)
    (hu : ∀ t, Continuous (u t) ∧ scaledH2 l (1/k) (u t) (A/(k*Real.sqrt k)))
    (hb : ∀ x ∈ ball (0:Plane) 1, ∀ t : ℝ, |a x t| ≤ B ∧ |c x t| ≤ D)
    (hW : ∀ x ∈ ball (0:Plane) 1, ∀ t : ℝ, W x t =
      wkb k (τ x t) (a x t) (c x t) - u t x) :
    ∀ x ∈ ball (0:Plane) 1, ∀ t, ‖W x t‖ ≤ B+D+P*A := by
  intro x hx t
  have hx' : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using ball_subset_closedBall hx
  have hs : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk
  have ht := (scale_trace hi hk ha (hu t).1 (hu t).2).2.2 x hx'
  rw [hW x hx t]
  exact (norm_sub_le _ _).trans (add_le_add
    (wkb_value hk (hb x hx t).1 (hb x hx t).2)
    (ht.trans (div_le_self (mul_nonneg hp ha) hs)))

#print axioms volume_remainder
#print axioms interior_amplitude
end Helmholtz.Paper.WKB
end
