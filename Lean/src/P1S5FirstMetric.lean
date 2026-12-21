import P1S5FirstResponse
import P1S5GradientWave
import P1S5Phase
import Helmholtz.P1S5EikonalOne

/-!
Class C. Lemma 5.9, source/main.tex 3102–3121.
The first eikonal coefficient is recovered for the actual projected
phases, using genuine spatial Fréchet derivatives at every point.
Higher eikonal orders are separate obligations.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair Helmholtz.Concentration.Lines
open Helmholtz.P1S5Cone Helmholtz.P1S5Angular Real Set Metric
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1700000

def metric (U : ListField) (h : ℝ) : MetricJet :=
  fun j z => (spatialEnergy (phase U h) j z 0).re

def profileOne (q : Plane → ℝ) (κ m h : ℝ) (z : Plane) :=
  2*κ*h^m*q !₂[z 0,z 1/h]

variable {G : Plane → ℂ} {c h κ m s B : ℝ} {J D : ℕ}
    {U : ListField} {F : Family} {z : Plane}

theorem metric_base (U : ListField) (h : ℝ) (z : Plane) : metric U h 0 z = 1 := by
  rw [metric,energy_zero (Φ:=phase U h) (t:=0) (fun _ => rfl),Complex.one_re]

theorem actual_energy (hg : ConeDecay G c D) (hc : 0 < c) (hd : 9 ≤ D)
    (hu : Built G κ m B J F U) (hj : 0 < J) (hh : h ∈ Ioc 0 1)
    (hf : FirstResponse G κ h m s U) (hz : ‖z‖ < 1) (t : ℝ) :
    spatialEnergy (phase U h) 1 z t =
      ((s*profileOne (reconstructed (imagPart G)) κ m h z:ℝ):ℂ) := by
  obtain ⟨X,X',X'',Y,Y',Y'',hx,hx',hy,hy',hv,he⟩ :=
    gradient_waves hg hc hd hh hz.le κ m s
  obtain ⟨C,hC,ht⟩ := first_taylor hg (by omega) hh hf hz.le hv
  obtain ⟨L,hL,hs⟩ := first_stack hu hj hh
  have hd' : HasFDerivAt (fun y => project true (U h y 0 0))
      (differential (project true X) (project true Y)) z := by
    refine project_spatial (F:=fun y => U h y 0 0) (F':=fun y => U h y 0 1)
      (F'':=fun y => U h y 0 2) (B:=C+L) (by positivity) hz ?_ hx hx' hy hy' ?_ true
    · intro y hy
      obtain ⟨h₀,h₁,h₂⟩ := hs y hy
      exact ⟨h₀,h₁,h₂.trans (le_add_of_nonneg_left hC)⟩
    intro y hy
    exact (ht _ hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hL) (sq_nonneg _))
  rw [energy_one (Φ:=phase U h) (t:=t) (fun _ => rfl) hd' (fun _ => rfl)]
  exact he t

theorem metric_first (hg : ConeDecay G c D) (hc : 0 < c) (hd : 9 ≤ D)
    (hu : Built G κ m B J F U) (hj : 0 < J) (hh : h ∈ Ioc 0 1)
    (hf : FirstResponse G κ h m s U) (hz : ‖z‖ < 1) :
    metric U h 1 z = s * profileOne (reconstructed (imagPart G)) κ m h z := by
  rw [metric,actual_energy hg hc hd hu hj hh hf hz,Complex.ofReal_re]

theorem eikonal_first (hg : ConeDecay G c D) (hc : 0 < c) (hd : 9 ≤ D)
    (hu : Built G κ m B J F U) (hj : 0 < J) (hh : h ∈ Ioc 0 1)
    (hf : FirstResponse G κ h m s U) : Eikonal (metric U h) (phase U h) 1 := by
  intro j hj' y hy t
  have hy' : ‖y‖ < 1 := lt_trans (mem_ball_zero_iff.mp hy) (by norm_num)
  change spatialEnergy (phase U h) j y t = _
  interval_cases j
  · rw [metric_base,Complex.ofReal_one]
    exact energy_zero (fun _ => rfl) _
  rw [metric_first hg hc hd hu hj hh hf hy']
  exact actual_energy hg hc hd hu hj hh hf hy' _

#print axioms metric_base
#print axioms actual_energy
#print axioms metric_first
#print axioms eikonal_first
end Helmholtz.P1S5Flow
end
