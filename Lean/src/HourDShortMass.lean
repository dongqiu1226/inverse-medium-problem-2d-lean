import HourSharedClock
import Helmholtz.P1S4GainPaired
import CoUnitPatch
import ScGeometricMiss

/-! Lemma 4.5. A single cutoff in a positive annulus suffices
at the diagonal. The factor h² in the cyclic kernel converts
the propagation weight into (h + |t|)⁻² in physical time. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.P1S4Actual
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Energy (Controlled controlled)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Paper.SmoothRows (diagMass)
variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {B : Symbol}
    {r R A D ε h t : ℝ} {x : Plane}

theorem velocity_miss {n : Plane → ℝ} (ha : Controlled n R A)
    (hn : 0 < n x) (hD : n x ≤ D) (hr : 0 < r)
    (hp : ∀ ξ, B x ξ ≠ 0 → ‖ξ‖ ∈ Icc r R)
    (ht : A*|t| ≤ r/D) : Miss n B (r/D) x x t := by
  intro ξ hx u hu
  have he := hn.trans_le hD
  have hs := ha (x,ξ) (hp ξ hx).2 u hu t
  have hv : 2*(r/D) ≤ ‖(2/n x) • ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/n x),
      show 2*(r/D) = 2/D*r by ring]
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hn hD) (hp ξ hx).1 hr.le
      (by positivity)
  have h₁ := norm_sub_le (x-(u (-t)).1) (x-t • ((2/n x) • ξ)-(u (-t)).1)
  rw [show x-(u (-t)).1-(x-t • ((2/n x) • ξ)-(u (-t)).1) = t • ((2/n x) • ξ)
    by abel,norm_smul,Real.norm_eq_abs,norm_sub_rev x (u (-t)).1] at h₁
  simp only [distance,sub_self,norm_zero,add_zero]
  change ‖x-t • ((2/n x) • ξ)-(u (-t)).1‖ ≤ A*|t|^2 at hs
  nlinarith only [h₁,hs,mul_le_mul_of_nonneg_right ht (abs_nonneg t),
    mul_le_mul_of_nonneg_left hv (abs_nonneg t)]

theorem short_mass (rules : Calculus) (M : Motion m) (H : Profile χ)
    (hr : 0 < r) (hR : 0 < R) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ B : Symbol, Pure B →
      (∀ x ξ, B x ξ ≠ 0 → ‖ξ‖ ∈ Icc r R) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ τ → ∀ x,
        ‖fieldKernel m B B χ h t x x‖ ≤ C*diagMass h t := by
  obtain ⟨A,hA,ha⟩ := controlled M.smooth hR
  obtain ⟨u,D,hu,hD,hn⟩ := M.smooth.1
  let τ := r/D/A
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨τ,hτ,?_⟩
  intro B hb hp
  have hg := Gain.paired M.smooth hb hb H (rules.gain M.smooth M.unique M.solves hb H)
  obtain ⟨C,hC,hg'⟩ := hg τ hτ (r/D) (by positivity) 2
  refine ⟨C,hC,?_⟩
  filter_upwards [ha,hn,hg',self_mem_nhdsWithin] with s ha' hn' hg'' hh t ht x
  have h : 0 < s := hh
  have hm := velocity_miss (t:=t) ha' (hu.trans_le (hn'.2 x).1) (hn'.2 x).2 hr (hp x)
    (by rw [mul_comm]; exact (le_div_iff₀ hA).mp ht)
  let a := t/(2*π*s)
  have he : s*tau a = t := by unfold a tau; field_simp
  have hx := hg'' x x a (by simp [he,distance,ht]) (by rw [he]; exact hm)
  simp only [Helmholtz.P1S4Actual.weight,distance,Helmholtz.P1S4Actual.paired,id_eq,he,sub_self,norm_zero,add_zero,norm_mul,
    norm_pow,Complex.norm_real,Real.norm_of_nonneg h.le] at hx
  rw [diagMass,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm _ ((s+|t|)^2)]
  rw [show (s+|t|)^2 = (1+|t|/s)^2*s^2 by field_simp <;> ring,mul_assoc]
  exact hx

#print axioms short_mass
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
