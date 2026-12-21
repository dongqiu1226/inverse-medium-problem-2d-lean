import Helmholtz.P1S4Gain

/-! Lemma 4.4, C. Reparametrize physical time by e=h/L.
The choices of positions and physical time may depend arbitrarily
on e. There is no regularity assumption on this choice. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual
open scoped Real
namespace Helmholtz.P1S4Local

structure Site (R D : ℝ) where
  x : Plane
  y : Plane
  s : ℝ
  output : ‖x‖ ≤ D
  pos : 0 < distance x y s
  bound : distance x y s ≤ R

variable {R D : ℝ}

namespace Site
variable (p : Site R D)

def L := distance p.x p.y p.s

def h (e : ℝ) := e*p.L

def time (e : ℝ) := p.s/(2*π*p.h e)

def center := p.L⁻¹ • (p.x-p.y)

def span := p.s/p.L

theorem positive : 0 < p.L := p.pos

theorem radius : p.L ≤ R := p.bound

theorem input : ‖p.y‖ ≤ R + D := by
  have hr : ‖p.x-p.y‖ ≤ R := (le_add_of_nonneg_left (abs_nonneg _)).trans p.bound
  rw [norm_sub_rev] at hr
  exact (norm_le_norm_sub_add p.y p.x).trans (add_le_add hr p.output)

theorem center_norm : ‖p.center‖ ≤ 1 := by
  rw [center,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p.positive).le,
    inv_mul_le_iff₀ p.positive,mul_one]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem span_abs : |p.span| ≤ 1 := by
  rw [span,abs_div,abs_of_pos p.positive,div_le_one p.positive]
  exact le_add_of_nonneg_right (norm_nonneg _)

theorem small {e : ℝ} (he : 0 < e) : 0 < p.h e := mul_pos he p.positive

theorem conversion {e : ℝ} (he : 0 < e) : p.h e * tau (p.time e) = p.s := by
  have ht := p.small he
  rw [time,tau]
  field_simp

theorem recover : p.L * p.span = p.s := by
  have hL := p.positive
  rw [span]
  field_simp

theorem physical : p.y + p.L • p.center = p.x := by
  rw [center,smul_inv_smul₀ p.positive.ne']
  abel

end Site

abbrev Track (R D : ℝ) := ℝ → Site R D

theorem small_parameter (p : Track R D) :
    Tendsto (fun e => (p e).h e) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have h₁ : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < (p e).h e := by
    filter_upwards [self_mem_nhdsWithin] with e he using (p e).small he
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,h₁⟩
  refine squeeze_zero' (h₁.mono fun _ he => he.le) (g:=fun e => e*R) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact mul_le_mul_of_nonneg_left (p e).radius (show 0 < e from he).le
  have ht : Tendsto (fun e : ℝ => e) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  simpa using ht.mul_const R

#print axioms Site.positive
#print axioms Site.radius
#print axioms Site.input
#print axioms Site.center_norm
#print axioms Site.span_abs
#print axioms Site.small
#print axioms Site.conversion
#print axioms Site.recover
#print axioms Site.physical
#print axioms small_parameter
end Helmholtz.P1S4Local
end
