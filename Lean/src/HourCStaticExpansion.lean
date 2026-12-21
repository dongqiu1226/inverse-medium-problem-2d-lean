import HourCStaticQuantizer

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


open scoped SchwartzMap
open Helmholtz.P1S4Evolution

def measured (m : ℝ → Plane → ℝ) (h : ℝ) (J : ℕ) (C : ℝ)
    (X X₀ : Op) : Prop :=
  ∃ A : ℕ → Op, (∀ j < 40, Charged m h J C (A j)) ∧
    ‖X - (X₀ + corrections h A)‖ ≤ C * P1S4Moving.gap h^42

/-- Degree-41 ordinary left expansion for a real spectral function
and a product A* A. The first derivative of the spectral principal
symbol is an input verified separately. The truncation order is
fixed, and the unweighted operator remainder is O(μ^42). -/
def OrdinaryExpansion : Prop :=
  ∀ m, UniformMetric m → ∀ g : 𝓢(ℝ,ℂ), (∀ r, star (g r) = g r) → ∀ A : StaticTest,
    ∃ J : ℕ, ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ V : Pair → Pair, Canonical ((fun t => (g t).re) ∘ reciprocal (m h)) V →
      ∀ y ∈ A.K,
      let Q := smooth (P1S4Resolvent.resolvent (m h) h) g
      let G := gram (A.operatorAt y h)
      let X := action h (A.horizontal y V)
      let Y := action h (A.vertical y V)
      let Z := A.common y h Q ((fun t => (g t).re) ∘ reciprocal (m h))
      measured m h J C (Q*G) (Z - Complex.I • (h • X)) ∧
        measured m h J C (G*Q) (Z + Complex.I • (h • Y))

theorem measured.bound {J : ℕ} {C D : ℝ} {X X₀ : Op} (hx : measured m h J C X X₀)
    (hc : 0 ≤ C) (hd : 1 ≤ D) (hh : 0 < h) (hu : h ≤ 1)
    (hJ : ∀ y, Charge m h J y → 0 ≤ y ∧ y ≤ D*unit h) :
    ‖X-X₀‖ ≤ (C+40*C*D)*unit h*P1S4Moving.gap h^2 := by
  obtain ⟨A,ha,hb⟩ := hx
  have he : X-X₀ = X-(X₀+corrections h A)+corrections h A := by abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (hb.trans (tail_gain hh hu hc))
    (sum_corrections hc hd hh hu hJ ha)).trans_eq ?_)
  ring

def MixedEstimates (A : Family) (p : Program χ) (m : ℝ → Plane → ℝ) (C h : ℝ) : Prop :=
  ∀ θ s, A.Region θ s →
    FirstProducts (gram (A.quant h θ s)) (clockOp m p h)
      (action h (A.xPart θ s (clockField p (m h))))
      (action h (A.pPart θ s (clockField p (m h)))) h C

theorem OrdinaryExpansion.mixed (law : OrdinaryExpansion) (hm : UniformMetric m)
    (p : Program χ) (A : Family) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), MixedEstimates A p m C h := by
  obtain ⟨J,C,hC,hl⟩ := law m hm p.q p.clock.real A.freeze
  obtain ⟨D,hD,hj⟩ := hm.charge J
  obtain ⟨c,_,hc,_,hk⟩ := hm.bounds
  filter_upwards [eventually_ge_atTop (C+40*C*D)] with E he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    hl,hj,hk] with h hh hu hf hg hd θ s hθ
  have hh' : 0 < h := hh
  have hu' : h ≤ 1 := (show h < 1 from hu).le
  have hp := clock_canonical p hd.1 (fun x => hc.trans_le (hd.2 x).1)
  obtain ⟨h₁,h₂⟩ := hf _ hp (θ,s) hθ
  rw [A.horizontal] at h₁
  rw [A.vertical] at h₂
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (unit_pos hh').le) (sq_nonneg (P1S4Moving.gap h))
  exact ⟨A.freeze.common (θ,s) h (clockOp m p h)
    (P1S4Exterior.profile p ∘ reciprocal (m h)),(h₁.bound hC.le hD hh' hu' hg).trans ht,(h₂.bound hC.le hD hh' hu' hg).trans ht⟩

#print axioms measured.bound
#print axioms OrdinaryExpansion.mixed
end Helmholtz.StaticConstruction
end
