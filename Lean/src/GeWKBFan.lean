import GeWKBFirstContact

/-!
Lemma 5.2, lines 1478–1514. Classification C.
Obtain the initial Euclidean collar, the signed Jacobi density and the
first two optical coefficients from a common family of Hamilton rays.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

def Fan (n : ScalarField) (X : ChartMap) (y : Plane) (T : ℝ) :=
  ∀ θ : ℝ, Launch n X y T θ

variable {n : ScalarField} {X : ChartMap} {y : Plane} {T s t r θ : ℝ}

theorem Fan.restrict (h : Fan n X y T) (ht : t ≤ T) : Fan n X y t := by
  intro u
  have hh := h u
  exact ⟨⟨hh.1.1,fun v hv ↦ hh.1.2 _ (Icc_subset_Icc le_rfl ht hv)⟩,hh.2⟩

theorem Fan.window (h : Fan n X y T) (hs : s ∈ Ioo (0:ℝ) T) (θ : ℝ) :
    PolarRays n X s θ := by
  have ht := (continuous_fst.tendsto (s,θ)).eventually (isOpen_Ioo.mem_nhds hs)
  filter_upwards [ht] with z hz
  exact ⟨hz.1,(h.restrict hz.2.le z.2).1⟩

theorem Fan.flat_near (h : Fan n X y T) (hn : FlatOutside n)
    (hs : s ∈ Ioo (0:ℝ) T) (hd : 1+s < ‖y‖) (θ : ℝ) :
    ∀ᶠ z in 𝓝 (s,θ), X z.1 z.2 = flatCone y z.1 z.2 ∧ 1 < ‖X z.1 z.2‖ := by
  have ht := (continuous_fst.tendsto (s,θ)).eventually (isOpen_Ioo.mem_nhds hs)
  have hu := ((continuous_const.add continuous_fst).tendsto (s,θ)).eventually
    (Iio_mem_nhds hd)
  filter_upwards [ht,hu] with z hz hz'
  exact (h.restrict hz.2.le z.2).flat hn hz.1.le hz'

theorem Fan.collar (h : Fan n X y T) (hn : FlatOutside n)
    (hs : s ∈ Ioo (0:ℝ) T) (hd : 1+s < ‖y‖) (θ : ℝ) :
    FlatCollar n X y s θ := by
  have hh := h.flat_near hn hs hd θ
  filter_upwards [hh,eventually_eventually_nhds.mpr hh] with z hz hz'
  exact ⟨hz'.mono (fun _ hu ↦ hu.1),hn _ hz.2.le⟩

theorem Fan.coefficients (h : Fan n X y T) (hn : FlatOutside n)
    (hr : 0 < r) (hs : s ∈ Ico r T) (hd : 1+s < ‖y‖) (θ : ℝ) :
    principal (angularDensity n X) s θ = flatPrincipal s ∧
    secondary (angularDensity n X) r s θ = flatSecondary s := by
  apply collar_coefficients hr hs.1
  intro t ht
  exact h.collar hn ⟨hr.trans_le ht.1,ht.2.trans_lt hs.2⟩ (by linarith [ht.2]) θ

theorem Fan.positive (h : Fan n X y T) (hn : FlatOutside n)
    (hr : r ∈ Ioc (0:ℝ) s) (hs : s < T) (hd : 1+r < ‖y‖)
    (hf : ∀ t ∈ Icc r s, angular X t θ ≠ 0) :
    0 < angularDensity n X s θ := by
  have hc := (h.collar hn ⟨hr.1,hr.2.trans_lt hs⟩ hd θ).agree.point
  exact (h.window ⟨hr.1.trans_le hr.2,hs⟩ θ).positive hr hc hf

#print axioms Fan.restrict
#print axioms Fan.window
#print axioms Fan.flat_near
#print axioms Fan.collar
#print axioms Fan.coefficients
#print axioms Fan.positive
end Helmholtz.Paper.WKB
end
