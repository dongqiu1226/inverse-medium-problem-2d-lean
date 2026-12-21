import HourCDisk

/-!
End of the off-axis branch of Lemma 6.2. The same separated chart
can be used for all frequency windows. Calculus data may depend on
the upper exponent J, but never on the requested error power.
-/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {r p : ℕ} (h : LensData r p) (F : ℝ → DiskOp)
    (A : Op ℂ LocalOp) (q : Bool → Slice ℂ)
    {S I : Type} [AddCommGroup S] [Module ℝ S]
    {z : OffAxis.Jets S I} {c radius : ℝ} (hp : OffAxis.Chart z c radius)

def WindowRules : Prop :=
  let M := diskModel h.model
  ∀ J : ℕ, 3 ≤ J →
  ∃ (B : LocalClass M J) (P : Operators J Directions X)
    (L : RealWindow.Flow (diskAlgebra M B) (diskChannel M F A q P)),
    Nonempty (Calculus L hp)

theorem elimination (rules : WindowRules h F A q hp) : Elimination h F A q := by
  let M := diskModel h.model
  intro J hJ a _
  obtain ⟨B,P,L,⟨K⟩⟩ := rules J hJ
  filter_upwards [actual_modes M F A q K (2*r) a] with N hw
  intro k hk x y n _ hn
  exact hw k hk x y n (by omega)

theorem decay (gps : ∀ k : ℝ, 1 ≤ k → GPSDirect k⁻¹ (F k))
    (rules : WindowRules h F A q hp) (J : ℕ) (hJ : 3 ≤ J) (a : ℝ) (ha : 0 < a) :
    let M := diskModel h.model
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ x y,
      ∀ n : ℕ, (n+1)%2=1 → n+1 < 2*r →
      ‖readTerm M N k (F k) n x (offAxis M k (F k) A (q false) (q true) y)‖ ≤ N^(-a) :=
  off_axis_decay h F A q gps (elimination h F A q hp rules) J hJ a ha

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem assemble (U : SphereChart E) (lee : LeeFlow (Phase ℂ))
    (principle : LocalPrinciple A lee) (loc : Localization A)
    (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    (strips : ∀ J : ℕ, 3 ≤ J → ∀ rev, StripInputs h F A q J rev)
    (rules : WindowRules h F A q hp)
    (far : ∀ J : ℕ, 3 ≤ J → ∀ a : ℝ, 0 < a →
      ∃ D N₀ : ℝ, 0 < D ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^J), ∀ x y,
      ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
      ∀ rev, DistantPieces h F A q U N k x y n rev (D*N^(-a))) :
    LocalInputs h F A q U lee :=
  ⟨principle,loc,h₁,h₂,h₃,strips,elimination h F A q hp rules,far⟩

#print axioms elimination
#print axioms decay
#print axioms assemble
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
