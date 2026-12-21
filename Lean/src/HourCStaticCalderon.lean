import HourCStaticGarding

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


/-!
Unpacking the operator seminorms of the higher-order coefficients.
The usual scalar CV estimate has no derivative gain built into it.
For each coefficient the product formula supplies a finite sum of
differential monomials. Every positive spatial degree contributes
a nonempty product of spatial jets. A uniform majorant for these
products is proved in HourCStaticCharge.
-/
open scoped SchwartzMap
open Helmholtz.P1S4Evolution

def leftComplex (h : ℝ) (f : Pair → ℂ) :=
  action h (fun z => (f z).re) + Complex.I • action h (fun z => (f z).im)

/-- Ordinary Calderón–Vaillancourt after conjugation by the unitary
dilation. The order of the finite seminorm is not fixed here. -/
def Calderon : Prop :=
  ∃ J : ℕ, ∃ D > (0:ℝ), ∀ h ∈ Ioc (0:ℝ) 1, ∀ f : Pair → ℂ,
    ContDiff ℝ ∞ f → HasCompactSupport f → ∀ C ≥ (0:ℝ),
    (∀ k ≤ J, ∀ z, ‖iteratedFDeriv ℝ k (f ∘ scalePhase h) z‖ ≤ C) →
      ‖leftComplex h f‖ ≤ D*C

def Monomials (m : ℝ → Plane → ℝ) (h : ℝ) (J : ℕ) (C x : ℝ) : Prop :=
  ∃ n : ℕ, ∃ b d : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ Charge m h J (d i)) ∧
    ∑ i, b i ≤ C ∧ x ≤ ∑ i, b i * d i

theorem Monomials.bound {r C x : ℝ} {J : ℕ} (hx : Monomials m h J C x)
    (hh : 0 < h) (hr : ∀ y, Charge m h J y → y ≤ r) : x ≤ C*r := by
  obtain ⟨n,b,d,hb,hc,hd⟩ := hx
  have hp : 0 ≤ r := (unit_pos hh).le.trans (hr _ .test)
  exact hd.trans ((Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hr _ (hb i).2) (hb i).1).trans
      (by rw [← Finset.sum_mul];exact mul_le_mul_of_nonneg_right hc hp))

def LocalExpansion (m : ℝ → Plane → ℝ) (h : ℝ) (J N : ℕ) (C : ℝ)
    (X X₀ : Op) : Prop :=
  ∃ f : ℕ → Pair → ℂ,
    (∀ j < 40, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
      ∀ k ≤ N, ∀ z, Monomials m h J C ‖iteratedFDeriv ℝ k (f j ∘ scalePhase h) z‖) ∧
    ‖X - (X₀ + corrections h (fun j => leftComplex h (f j)))‖ ≤ C*P1S4Moving.gap h^42

theorem LocalExpansion.measured {X Y : Op} {J N : ℕ} {C D : ℝ}
    (hx : LocalExpansion m h J N C X Y) (hh : 0 < h) (hc : 0 < C) (hd : 0 < D)
    (cv : ∀ f : Pair → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ M ≥ (0:ℝ),
      (∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k (f ∘ scalePhase h) z‖ ≤ M) →
      ‖leftComplex h f‖ ≤ D*M) :
    StaticConstruction.measured m h J ((1+D)*C) X Y := by
  obtain ⟨f,hf,he⟩ := hx
  refine ⟨fun j => leftComplex h (f j),?_,he.trans ?_⟩
  · intro j hj r hr
    have hp : 0 ≤ r := (unit_pos hh).le.trans (hr _ .test)
    obtain ⟨hs,hk,hb⟩ := hf j hj
    refine (cv _ hs hk (C*r) (by positivity)
      (fun k hle z => (hb k hle z).bound hh hr)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hc.le) hp
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc.le
    (le_add_of_nonneg_right hd.le)) (pow_nonneg (gap_nonneg hh) _)

/-- Static product and functional-calculus expansion, with no
operator norm claim about the individual coefficient symbols.
The integer N denotes an arbitrary finite number of seminorms. -/
def SymbolExpansion : Prop :=
  ∀ m, UniformMetric m → ∀ g : 𝓢(ℝ,ℂ), (∀ r, star (g r) = g r) →
    ∀ (A : StaticTest) (N : ℕ),
      ∃ J : ℕ, ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ V : Pair → Pair, Canonical ((fun t => (g t).re) ∘ reciprocal (m h)) V →
      ∀ y ∈ A.K,
      let Q := smooth (P1S4Resolvent.resolvent (m h) h) g
      let G := gram (A.operatorAt y h)
      let X := action h (A.horizontal y V)
      let Y := action h (A.vertical y V)
      let Z := A.common y h Q ((fun t => (g t).re) ∘ reciprocal (m h))
      LocalExpansion m h J N C (Q*G) (Z - Complex.I • (h • X)) ∧
        LocalExpansion m h J N C (G*Q) (Z + Complex.I • (h • Y))

theorem SymbolExpansion.ordinary (law : SymbolExpansion) (cv : Calderon) :
    OrdinaryExpansion := by
  obtain ⟨N,D,hD,hcv⟩ := cv
  intro m hm g hg A
  obtain ⟨J,C,hC,h⟩ := law m hm g hg A N
  refine ⟨J,(1+D)*C,by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with h hh hp hu V hv y hy
  have he : h ∈ Ioc (0:ℝ) 1 := ⟨hp,(show h < 1 from hu).le⟩
  obtain ⟨h₁,h₂⟩ := hh V hv y hy
  exact ⟨h₁.measured he.1 hC hD (hcv _ he),h₂.measured he.1 hC hD (hcv _ he)⟩

#print axioms Monomials.bound
#print axioms LocalExpansion.measured
#print axioms SymbolExpansion.ordinary
end Helmholtz.StaticConstruction
end
