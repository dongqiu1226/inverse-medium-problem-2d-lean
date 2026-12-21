import GeWKBDensityFamily
import GeAxis

/-!
Lemma 5.2, lines 1499–1514. Classification C.
C⁴ ray coordinates give the third derivatives of the signed polar
density. The leading amplitude is taken only where the density is
positive. These assertions are local in both s and θ.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → ℝ → E} {j : Polar} {s θ : ℝ} {m : ℕ}

def ChartC (d : ℕ) (f : ℝ → ℝ → E) (s θ : ℝ) :=
  NearC d (Function.uncurry f) (s,θ)

theorem ChartC.at_point (h : ChartC m f s θ) :
    ContDiffAt ℝ m (Function.uncurry f) (s,θ) := NearC.at_point h

theorem ChartC.radial (h : ChartC (m+1) f s θ) :
    ChartC m (OpticalWKB.radial f) s θ := by
  have hh : NearC (m+1) (Function.uncurry f) (s,θ) := h
  apply (hh.axis_at (n := m) (1,0) le_rfl).congr
  filter_upwards [hh.around] with x hx
  exact (horizontal (H := f) (s := x.1) (θ := x.2) (hx.diff (by omega))).deriv

theorem ChartC.angular (h : ChartC (m+1) f s θ) :
    ChartC m (OpticalWKB.angular f) s θ := by
  have hh : NearC (m+1) (Function.uncurry f) (s,θ) := h
  apply (hh.axis_at (n := m) (0,1) le_rfl).congr
  filter_upwards [hh.around] with x hx
  exact (vertical (H := f) (s := x.1) (θ := x.2) (hx.diff (by omega))).deriv

theorem ChartC.lower {d : ℕ} (h : ChartC m f s θ) (hd : d ≤ m) :
    ChartC d f s θ := NearC.mono h hd

theorem ChartC.density {X : ChartMap} {n : ScalarField}
    (hx : ChartC 4 X s θ) (hn : NearC 3 n (X s θ)) :
    ChartC 3 (angularDensity n X) s θ := by
  have hv : NearC 3 (Function.uncurry X) (s,θ) := hx.lower (by decide)
  have hm := NearC.comp (f := Function.uncurry X) (x := (s,θ)) hn hv
  filter_upwards [hm,hx.radial,hx.angular] with p hp hu hw
  exact hp.mul (hw.inner ℝ (quarter.contDiff.contDiffAt.comp p hu))

theorem ChartC.principal_raw (h : ChartC m j s θ) (hj : 0 < j s θ) :
    ChartC m (leading j) s θ := by
  have hh := h.at_point.continuousAt
  have hu : ∀ᶠ p in 𝓝 (s,θ), 0 < Function.uncurry j p :=
    hh.tendsto.eventually (Ioi_mem_nhds hj)
  filter_upwards [h,hu] with p hp hv
  exact (hp.sqrt hv.ne').inv (Real.sqrt_pos.mpr hv).ne'

theorem ChartC.principal_amp (h : ChartC m j s θ) (hj : 0 < j s θ) :
    ChartC m (principal j) s θ := by
  filter_upwards [h.principal_raw hj] with p hp
  exact contDiffAt_const.mul hp

#print axioms ChartC.at_point
#print axioms ChartC.radial
#print axioms ChartC.angular
#print axioms ChartC.lower
#print axioms ChartC.density
#print axioms ChartC.principal_raw
#print axioms ChartC.principal_amp
end Helmholtz.Paper.WKB
end
