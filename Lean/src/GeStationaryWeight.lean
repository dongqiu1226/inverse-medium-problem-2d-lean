import GeStationaryComparison
import GeWKBEikonal

/-!
Lemma 5.7, lines 1905–1909. Classification C.
Use a bounded version of (1-p²)⁻¹ to avoid singular multiplication
on all of the incoming L² space. It is at least one everywhere and
is exact on every participating oriented interior pair.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def capWeight (c u : ℝ) := max 1 (min ((c^2)⁻¹) u⁻¹)

def weight (c : ℝ) (q : PairY) := capWeight c (1-q.2^2)

def density (F : Optics) (c : ℝ) (e : Bool) (q : PairX) :=
  capWeight c ((F.mu q e)^2)

def spreading (F : Optics) : RayForms.Kernel := fun x y ↦ F.jacobi (x,y)

theorem cap_bounds {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (u : ℝ) :
    capWeight c u ∈ Icc (1:ℝ) ((c^2)⁻¹) := by
  have hh : (1:ℝ) ≤ (c^2)⁻¹ :=
    (one_le_inv₀ (by positivity)).mpr (by nlinarith)
  exact ⟨le_max_left _ _,max_le hh (min_le_left _ _)⟩

theorem cap_exact {c m : ℝ} (hc : 0 < c) (hm : m ∈ Icc c 1) :
    capWeight c (m^2) = (m^2)⁻¹ := by
  have hp := hc.trans_le hm.1
  have h₀ : (m^2)⁻¹ ≤ (c^2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ hc.le hm.1 _)
  have h₁ : (1:ℝ) ≤ (m^2)⁻¹ :=
    (one_le_inv₀ (by positivity)).mpr (by nlinarith [hm.2])
  rw [capWeight,min_eq_right h₀,max_eq_right h₁]

theorem weight_ge (c : ℝ) (q : PairY) : 1 ≤ weight c q := le_max_left _ _

theorem weight_meas (c : ℝ) : Measurable (weight c) := by
  unfold weight capWeight
  fun_prop

theorem density_meas {F : Optics} {R c : ℝ} (h : Geometry F R c) (e : Bool) :
    Measurable (density F c e) := by
  have hh := h.2.2.2.1 e
  unfold density capWeight
  fun_prop

theorem density_exact {F : Optics} {R c : ℝ} {q : PairX}
    (h : Geometry F R c) (hq : Distinct R q) (e : Bool) :
    density F c e q = ((F.mu q e)^2)⁻¹ := by
  obtain ⟨_,_,hm,hm',_,_⟩ := (h.2.2.2.2 q hq).2 e
  exact cap_exact h.1 ⟨hm,hm'⟩

#print axioms cap_bounds
#print axioms cap_exact
#print axioms weight_ge
#print axioms weight_meas
#print axioms density_meas
#print axioms density_exact
end Helmholtz.Paper.Stationary.Polar
end
