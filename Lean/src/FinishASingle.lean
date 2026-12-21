import FinishAExterior

/-! Compact test version of the classical static Taylor formula.
Only one coefficient field and ordinary compact symbols appear
here. Constants at infinity and parameter families are handled
in the subsequent deductions, with no uniformity in the scale
required of those families beyond the specified seminorms. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Test Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior
open scoped ContDiff InnerProduct SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed

/-- [Z] Chapters 4 and 14. Local Taylor coefficients for two
compact operands and for each one separately. The last two
placements account for terms linear in one of the compact parts.
Here h is the original parameter and h^(1-ρ) the Taylor parameter. -/
def ScalarTaylor :=
  ∀ f : 𝓢(ℝ,ℂ), (∀ t, star (f t) = f t) → ∀ L N : ℕ, ∃ j F : ℕ,
    ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B → ∃ D > (0:ℝ),
    ∀ h, InRange h → ∀ m : Plane → ℝ, MetricAt h c C B j m →
    ∀ J : Op, P1S4Resolvent.IsResolvent m h J → IsSelfAdjoint J →
    ∀ a b : Pair → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      ContDiff ℝ ∞ b → HasCompactSupport b →
      FixedJets j B (a ∘ scalePhase h) → FixedJets j B (b ∘ scalePhase h) →
    ∀ s : Side,
      let Q := smooth J f
      let q := (fun t => (f t).re) ∘ reciprocal m
      let T := Taylor (fun _ => m) a b h L N F D
      T (s.place Q ((action h a)† * action h b)) (leading s h q (a*b) (adjointTerm a b)) ∧
      T (s.place Q ((action h a)†)) (leading s h q a (mixedTrace a)) ∧
      T (s.place Q (action h b)) (leading s h q b 0)

theorem Taylor.at_scale {m n : ℝ → Plane → ℝ} {a b : Pair → ℝ}
    {h C : ℝ} {L N F : ℕ} {X Y : Op}
    (p : Taylor m a b h L N F C X Y) (he : m h = n h) :
    Taylor n a b h L N F C X Y := by
  have hs (z : Pair) : Leaf.amount m a b h z = Leaf.amount n a b h z := by
    funext l
    cases l <;> simp only [Leaf.amount,he]
  obtain ⟨u,hu,hr⟩ := p
  refine ⟨u,?_,hr⟩
  intro i hi
  obtain ⟨hd,hk,hb⟩ := hu i hi
  refine ⟨hd,hk,?_⟩
  intro k hj z
  obtain ⟨r,c,d,ha,hc,ht⟩ := hb k hj z
  refine ⟨r,c,d,ha,hc,?_⟩
  simpa only [size,hs] using ht

theorem ScalarTaylor.exterior (t : ScalarTaylor) : ExteriorTaylor := by
  intro f hf L N
  obtain ⟨j,F,hj⟩ := t f hf L N
  refine ⟨j,F,?_⟩
  intro c C B u v hc hC hB
  obtain ⟨D,hD,hd⟩ := hj c C B hc hC hB
  refine ⟨D+|v| * D+|u| * D,by positivity,?_⟩
  intro h r m hm a b ha ha' hb hb' ja jb s
  obtain ⟨R,hR⟩ := limit_of_compact ha ha'
  obtain ⟨S,hS⟩ := limit_of_compact hb hb'
  have hq := smooth_profile hm.smooth (fun x => hc.trans_le (hm.values x).1) f
  obtain ⟨pair,left,right⟩ := hd h r (m h) hm _
    (hm.realized hc hC).1 (hm.realized hc hC).2 a b ha ha' hb hb' ja jb s
  have h₀ := combine_order s r.1 _ hq (hR.extend (le_max_left R S))
    (hS.extend (le_max_right R S)) u v pair left right
  exact h₀.at_scale (n:=m) rfl

#print axioms ScalarTaylor.exterior
end Helmholtz.StaticConstruction.Standard.Fixed
end
