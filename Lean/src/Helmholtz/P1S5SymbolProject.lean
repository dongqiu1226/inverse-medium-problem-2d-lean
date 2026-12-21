import Helmholtz.P1S5Symbol
import Helmholtz.P1S5SpatialGraph

/-!
Class C. Lemma 5.9, source/main.tex 3082–3104.
Projection preserves every spatial symbol class with exactly a
one-half loss in its h exponent. Differentiate on the closed
angular graph at each point, with no mixed regularity premise.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000


def Projects (σ : Bool) (f g u : ScaledField) :=
  ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ < 1 →
    ∃ v w : Wave, asReal v = f h z ∧ asReal w = g h z ∧ Graph v w ∧
      asReal (project σ v) = u h z

variable {A : Set Plane} {p q : ℝ} {N : ℕ} {f g : ScaledField}

variable {u : ScaledField} {σ : Bool}

theorem Projects.gradient (he : Projects σ f g u)
    (hf : Control A p f) (hg : Control A q g) {h : ℝ} (hh : h ∈ Ioc 0 1)
    {z : Plane} (hz : ‖z‖ < 1) :
    Spatial z (u h) ∧ ∀ i : Fin 2, ∃ v w : Wave,
      asReal v = part i f h z ∧ asReal w = part i g h z ∧ Graph v w ∧
        asReal (project σ v) = part i u h z := by
  obtain ⟨X,hX,hx⟩ := hf.1 h hh z hz
  obtain ⟨Y,hY,hy⟩ := hg.1 h hh z hz
  have he' : ∀ᶠ y in 𝓝 z, Graph (X y) (Y y) ∧ asReal (project σ (X y)) = u h y := by
    filter_upwards [near_unit hz,hx,hy] with y h₀ h₁ h₂
    obtain ⟨v,w,hv,hw,ha,hb⟩ := he h hh y h₀
    rw [wave_extensional (h₁.trans hv.symm),wave_extensional (h₂.trans hw.symm)]
    exact ⟨ha,hb⟩
  have hG := he'.mono (fun _ h => h.1)
  have hU := he'.mono (fun _ h => h.2)
  obtain ⟨L,hL,hP⟩ := project_derivative hX.hasFDerivAt hY.hasFDerivAt hG σ
  refine ⟨⟨_,hL.differentiableAt,hU⟩,?_⟩
  intro i
  refine ⟨_,_,(wave_derivative hX hx (basisVec i)).symm,
    (wave_derivative hY hy (basisVec i)).symm,
    graph_derivative hX.hasFDerivAt hY.hasFDerivAt hG (basisVec i),?_⟩
  rw [part,wave_derivative hL.differentiableAt hU,hL.fderiv,hP]

theorem Projects.control (he : Projects σ f g u) (hf : Control A p f)
    (hg : Control A (p-1) g) : Control A (p-1/2) u := by
  obtain ⟨C,hC,hc⟩ := hf.2
  obtain ⟨D,hD,hd⟩ := hg.2
  refine ⟨fun _ hh _ hz => (he.gradient hf hg hh hz).1,2*(C+D),by positivity,?_⟩
  intro h hh z ha hz t
  have hp := hh.1
  obtain ⟨v,w,hv,hw,hG,hU⟩ := he h hh z hz
  have hx : ‖v‖ ≤ C*h^p := real_bound (by positivity) (by rw [hv];exact hc h hh z ha hz)
  have hy : ‖w‖ ≤ D*h^(p-1) := real_bound (by positivity)
    (by rw [hw];exact hd h hh z ha hz)
  have hx' : ‖v‖ ≤ (C+D)*h^p := hx.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
  have hy' : h*‖w‖ ≤ (C+D)*h^p := by
    refine (mul_le_mul_of_nonneg_left hy hp.le).trans ?_
    rw [mul_left_comm,show h*h^(p-1)=h^p by
      exact (show h*h^(p-1) = h^(1+(p-1)) by rw [Real.rpow_add hp,Real.rpow_one]).trans (by ring_nf)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity)
  rw [← hU]
  refine ((project σ v).norm_coe_le_norm _).trans ((hG.bound σ hp hx' hy').trans_eq ?_)
  rw [Real.sqrt_eq_rpow,Real.rpow_sub hp]
  ring

theorem Projects.symbol (he : Projects σ f g u) (hf : Symbol A N p f)
    (hg : Symbol A N (p-1) g) : Symbol A N (p-1/2) u := by
  induction N generalizing f g u p with
  | zero => exact he.control hf.base hg.base
  | succ N ih =>
    refine ⟨he.control hf.base hg.base,?_⟩
    intro i
    have hd : Projects σ (part i f) (part i g) (part i u) :=
      fun _ hh _ hz => (he.gradient hf.base hg.base hh hz).2 i
    rw [show p-1/2-1 = p-1-1/2 by ring]
    exact ih hd (hf.next i) (hg.next i)

#print axioms Projects.gradient
#print axioms Projects.control
#print axioms Projects.symbol
end Helmholtz.P1S5Flow
end
