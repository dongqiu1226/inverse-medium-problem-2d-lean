import Helmholtz.P1S5ProjectSpatial
import Helmholtz.P1S5Circle

/-!
Class C. Lemma 5.9, source/main.tex 3082–3112.
The angular derivative graph is closed in the uniform norm. Taking
spatial differences in this graph commutes with the sign projection,
at a cost of one angle derivative.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open Helmholtz.Concentration Real Filter
open scoped Topology
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1500000

variable {f g : Plane → Wave} {z : Plane} {A B : Plane →L[ℝ] Wave}

theorem graph_closed {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v : ι → Wave} {x y : Wave}
    (hx : Tendsto u l (𝓝 x)) (hy : Tendsto v l (𝓝 y))
    (he : ∀ᶠ i in l, Graph (u i) (v i)) : Graph x y := by
  have h₁ : TendstoUniformly (fun i => asReal (u i)) (asReal x) l :=
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hx).comp (fun t : ℝ => (t:Angle))
  have h₂ : TendstoUniformly (fun i => asReal (v i)) (asReal y) l :=
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hy).comp (fun t : ℝ => (t:Angle))
  exact fun t => hasDerivAt_of_tendstoUniformly h₂ he (fun s => h₁.tendsto_at s) t

theorem graph_derivative (hf : HasFDerivAt f A z) (hg : HasFDerivAt g B z)
    (he : ∀ᶠ u in 𝓝 z, Graph (f u) (g u)) (v : Plane) : Graph (A v) (B v) := by
  apply graph_closed (hf.hasLineDerivAt v).tendsto_slope_zero
    (hg.hasLineDerivAt v).tendsto_slope_zero
  have ht : Tendsto (fun t : ℝ => z+t • v) (𝓝[≠] (0:ℝ)) (𝓝 z) := by
    simpa using! ((continuous_const (y:=z)).add (continuous_id.smul
      (continuous_const (y:=v)))).continuousWithinAt (x:=(0:ℝ)) (s:={0}ᶜ) |>.tendsto
  filter_upwards [ht.eventually he] with t h
  exact (h.sub he.self_of_nhds).smul _

theorem project_derivative (hf : HasFDerivAt f A z) (hg : HasFDerivAt g B z)
    (he : ∀ᶠ u in 𝓝 z, Graph (f u) (g u)) (σ : Bool) :
    ∃ L : Plane →L[ℝ] Wave, HasFDerivAt (fun u => project σ (f u)) L z ∧
      ∀ v, L v = project σ (A v) := by
  have ha := graph_derivative hf hg he
  let L : Plane →ₗ[ℝ] Wave :=
    { toFun := fun v => project σ (A v)
      map_add' := fun u v => by rw [map_add,(ha u).project_add (ha v)]
      map_smul' := fun t v => by rw [map_smul,(ha v).project_smul]; rfl }
  refine ⟨L.toContinuousLinearMap,?_,fun _ => rfl⟩
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hf hg
  intro ε hε
  have he' := half_pos hε
  filter_upwards [he,hf he',hg he'] with u hu hv hw
  have hh := (hu.sub he.self_of_nhds).sub (ha (u-z))
  have hk := hh.bound σ zero_lt_one hv (by simpa using hw)
  rw [(hu.sub he.self_of_nhds).project_sub (ha (u-z)),
    hu.project_sub he.self_of_nhds,sqrt_one,div_one] at hk
  exact hk.trans_eq (by ring)

#print axioms graph_closed
#print axioms graph_derivative
#print axioms project_derivative
end Helmholtz.P1S5Angular
end
