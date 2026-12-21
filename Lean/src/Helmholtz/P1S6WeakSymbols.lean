import Helmholtz.P1S6DefectRate

/-! Lemma 6.3, lines 2513–2555. Class C. The symbols T and C are in the compact spatial class tested against the local differential operator. The elliptic coefficients require a separate support argument. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter
open scoped Topology

def Spatial (a : Slice E) :=
  SymbolSequence orderMinusTwo (fun _ => a) ∧ ∀ p, a p ≠ 0 → ‖p.1‖ ≤ 3

variable (e : Fin 2 → E)

omit [FiniteDimensional ℝ E] in
theorem frozen_order {a : ℝ → Phase E → ℝ} (ha : Weighted (fun x => (W x)⁻¹) a)
    (x : Regime) : SymbolSequence orderMinusTwo (fun _ => input a 0 x) := by
  have h := normalize_symbol (w:=orderMinusTwo) ha 0
    (N:=fun _ => x.N) (b:=fun _ => x.b) (fun _ => x.hn) (fun _ => x.hb)
  refine ⟨fun i => ?_,fun n => ?_⟩
  · simpa [input] using h.1 0
  obtain ⟨C,hc⟩ := h.2 n
  exact ⟨C,fun _ y => by simpa [input] using hc 0 y⟩

theorem T_spatial (i : ℕ) (x : Regime) : Spatial (input (M.T lee e i) 0 x) := by
  refine ⟨frozen_order (M.T_order lee e i) x,fun p hp => ?_⟩
  by_contra! h
  have hz : γ E p.1 = 0 := γ_zero h.le
  exact hp (mul_eq_zero_of_left hz _)

theorem C_spatial (bg : M.Background) (i : ℕ) (x : Regime) :
    Spatial (input (M.C e i) 0 x) := by
  refine ⟨frozen_order (M.C_bound e i) x,fun p hp => ?_⟩
  by_contra! h
  have he : ∀ᶠ y in 𝓝 (pin x.b p), M.offShell x.N y = 0 := by
    have h₀ : 3 < ‖pos (pin x.b p)‖ := h
    filter_upwards [(pos (E:=E)).continuous.norm.continuousAt.eventually (lt_mem_nhds h₀)]
      with y hy
    have hs : pos y ∉ tsupport M.χ := by
      intro hh
      have hk := (bg.inside _ hh).1
      exact (le_of_lt hy).not_gt (by linarith)
    rw [offShell,initialSource,(M.q_locally_zero hs x.N).1,zero_mul,sub_zero]
  exact hp (mul_eq_zero_of_right _ (M.elliptic_zero e i _ he))

#print axioms frozen_order
#print axioms T_spatial
#print axioms C_spatial
end Model
end Helmholtz.Instability.P1Flow

