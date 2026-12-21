import FinishAContractions

/-! Local left Taylor formula, [Z] Chapters 4 and 14.
The spectral factor is f of the bounded resolvent. Its Weyl
subprincipal coefficient vanishes for the symmetric weighting
m^(-1/2)(-Δ)m^(-1/2). The change to left coordinates contributes
one half of the mixed trace. We use the rule separately for
each placement of the scalar factor. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Test Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff InnerProduct SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed

inductive Side | before | after

def Side.place (side : Side) (Q G : Op) :=
  match side with
  | .before => Q*G
  | .after => G*Q

def zeroAndOne (side : Side) (h : ℝ) (Q : Op) (q a b : Pair → ℝ) (c : ℝ) :=
  let F := residue c (a*b)
  let U := c • Q + action h (q*F) - Complex.I • ((h/2:ℝ) •
    action h (mixedTrace q * F + q * (fun z => 2 * adjointTerm a b z)))
  match side with
  | .before => U - Complex.I • (h • action h (fun z => dir (dp q z,0) (a*b) z))
  | .after => U + Complex.I • (h • action h (fun z => -dir (0,dx q z) (a*b) z))

theorem left_terms {a b : Pair → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : ℝ) (Q : Op) (q : Pair → ℝ) (c : ℝ) :
    zeroAndOne .before h Q q a b c = firstLeft h Q q a b c := by
  unfold firstLeft commonTerm zeroAndOne
  dsimp only
  rw [combination ha hb]
  <;> rfl

theorem right_terms {a b : Pair → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : ℝ) (Q : Op) (q : Pair → ℝ) (c : ℝ) :
    zeroAndOne .after h Q q a b c = firstRight h Q q a b c := by
  have he : (fun z => -dir (0,dx q z) (a*b) z) =
      fun z => fderiv ℝ (a*b) z (0,(hamiltonian q z).2) := by
    funext z
    rw [dir,← map_neg]
    change fderiv ℝ (a*b) z (-(0:Plane),-dx q z) = fderiv ℝ (a*b) z (0,-dx q z)
    rw [neg_zero]
  unfold firstRight commonTerm zeroAndOne
  dsimp only
  rw [combination ha hb,he]

/-- A single finite symbolic product at a single scale. Test bounds
are imposed in the dilated variables and may have arbitrary constant
exterior values. The jet count j and leaf count F may depend on
the requested order but not on the member of the bounded set.
This rule has no λ-gain, no Gram or diagonal restriction and no
propagation conclusion. -/
def ExteriorTaylor :=
  ∀ f : 𝓢(ℝ,ℂ), (∀ t, star (f t) = f t) → ∀ L N : ℕ, ∃ j F : ℕ,
    ∀ c C B u v : ℝ, 0 < c → 0 < C → 0 < B → ∃ D > (0:ℝ),
    ∀ h, InRange h → ∀ m : ℝ → Plane → ℝ, MetricAt h c C B j (m h) →
    ∀ a b : Pair → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      ContDiff ℝ ∞ b → HasCompactSupport b →
      FixedJets j B (a ∘ scalePhase h) → FixedJets j B (b ∘ scalePhase h) →
    ∀ side : Side,
      let A := plusConstant u a
      let B' := plusConstant v b
      let Q := smooth (P1S4Resolvent.resolvent (m h) h) f
      let q := (fun t => (f t).re) ∘ reciprocal (m h)
      let G := (quantizeConstant h u a)† * quantizeConstant h v b
      Taylor m a b h L N F D (side.place Q G) (zeroAndOne side h Q q A B' (u*v))

variable {N j : ℕ} {h c C B D : ℝ} {a : Pair → ℝ} {m : Plane → ℝ}

theorem FixedJets.lower (ha : FixedJets N C a) (hn : j ≤ N) (hu : C ≤ D) :
    FixedJets j D a := fun i hi z => (ha i (hi.trans hn) z).trans hu

theorem FixedJets.scale (ha : FixedJets N C a) (hs : ContDiff ℝ ∞ a)
    (r : InRange h) : FixedJets N C (a ∘ scalePhase h) :=
  fun i hi z => (r.contract hs i z).trans (ha i hi _)

theorem MetricAt.raise (p : MetricAt h c C B j m) (hb : B ≤ D) :
    MetricAt h c C D j m :=
  ⟨p.smooth,p.values,fun i hi hu x => (p.jets i hi hu x).trans hb⟩

theorem plus_constant (ha : ContDiff ℝ ∞ a) (u : ℝ) : ContDiff ℝ ∞ (plusConstant u a) :=
  contDiff_const.add ha

end Helmholtz.StaticConstruction.Standard.Fixed
end
