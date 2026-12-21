import GeWKBSecondary

/-!
Lemma 5.2, lines 1499–1514. Classification C.
Pull both optical amplitudes to the same open planar chart.
The phase is the first inverse coordinate. No differential equation
for the amplitudes is assumed.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

abbrev Back := Plane → Coordinates

def BackChart (X : ChartMap) (Q : Back) (s θ : ℝ) :=
  NearC 4 Q (X s θ) ∧ ∀ᶠ p in 𝓝 (s,θ), Q (X p.1 p.2) = p

def pullPolar (Q : Back) (f : Polar) : ScalarField :=
  fun z ↦ Function.uncurry f (Q z)

def polarTime (Q : Back) : ScalarField := pullPolar Q flat

variable {n φ a b c : ScalarField} {X : ChartMap} {Q : Back} {y : Plane}
  {r T s θ k : ℝ} {f : Polar} {m : ℕ}

theorem BackChart.value (hq : BackChart X Q s θ) : Q (X s θ) = (s,θ) :=
  hq.2.self_of_nhds

theorem BackChart.trace (hq : BackChart X Q s θ) (f : Polar) :
    Coincide (polarValue X (pullPolar Q f)) f s θ := by
  filter_upwards [hq.2] with p hp
  exact congrArg (Function.uncurry f) hp

theorem BackChart.pull (hq : BackChart X Q s θ) (hm : m ≤ 4)
    (hf : ChartC m f s θ) : NearC m (pullPolar Q f) (X s θ) := by
  have ht : NearC m (Function.uncurry f) (Q (X s θ)) := by rw [hq.value]; exact hf
  exact ht.comp (hq.1.mono hm)

theorem BackChart.time (hq : BackChart X Q s θ) :
    NearC 4 (polarTime Q) (X s θ) :=
  hq.pull le_rfl (NearC.of_contDiff contDiff_fst (s,θ))

theorem Fan.pulled_amplitudes (h : Fan n X y T) (hn : FlatOutside n)
    (hr : r ∈ Ioc (0:ℝ) s) (hs : s < T) (hd : 1+r < ‖y‖)
    (hf : ∀ t ∈ Icc r s, angular X t θ ≠ 0)
    (hX : ∀ t ∈ Icc r s, ChartC 4 X t θ)
    (hN : ∀ t ∈ Icc r s, NearC 3 n (X t θ)) (hq : BackChart X Q s θ) :
    let j := angularDensity n X
    NearC 3 (pullPolar Q (principal j)) (X s θ) ∧
    NearC 1 (pullPolar Q (secondary j r)) (X s θ) ∧
    0 < pullPolar Q (principal j) (X s θ) := by
  obtain ⟨h₀,h₁,_⟩ := h.regular hn hr hs hd hf hX hN
  refine ⟨hq.pull (by decide) h₀,hq.pull (by decide) h₁,?_⟩
  have hj := h.positive hn hr hs hd hf
  change 0 < Function.uncurry (principal (angularDensity n X)) (Q (X s θ))
  rw [hq.value]
  exact mul_pos factor_pos (leading_pos hj)

#print axioms BackChart.value
#print axioms BackChart.trace
#print axioms BackChart.pull
#print axioms BackChart.time
#print axioms Fan.pulled_amplitudes
end Helmholtz.Paper.WKB
end
