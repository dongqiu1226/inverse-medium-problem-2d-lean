import HourEPath

/-! main.tex 1926–1957 and 1989–2012. Derive all components of
RayAnalysis from the two uncut Sobolev mapping properties, the
normal-operator splitting, endpoint geometry and convolution laws. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.Diff (regular)
open Helmholtz.P1S5Flow (supportCost)
open Helmholtz.Nontrapping (mediumDifference uniform_of_pointwise)
open MeasureTheory Filter Set FourierTransform
open scoped Real
set_option maxHeartbeats 3000000

variable {s : Survey} {S : Set Medium} {A C δ β ε R : ℝ} {l : ℕ} {a b : Medium}

structure RayRowsE (s : Survey) (S : Set Medium) (a : Medium) (l : ℕ) (C δ : ℝ) where
  e : EndpointE s C
  path : FamilyE s S a C C δ e
  q : FilterE s C
  k : MultiplierProbe s.D C
  r : RieszRowsE s a C
  high : ∀ w, firstRegular w → periodic2 w (period s.b) →
    MassE (q.op (e.read w)) positiveE (C*sobOne (period s.b) w)
  split : ∀ b ∈ S, ∃ G, MassE G positiveE (C*weakError a b) ∧
    𝓕 (mediumDifference a b) = q.op (datum s a b) + G
  convolution : ∀ b ∈ S, ∀ R : ℝ, 1 ≤ R → ∀ x,
    inverseE (maskE l R*q.op (datum s a b)) x = s.response a b (k.test R x)
  derivative : ∀ R : ℝ, 1 ≤ R → ∀ x, ∀ w, firstRegular w → periodic2 w (period s.b) →
    inverseE (maskE l R*q.op (e.read w)) x = r.output e w R x

structure CoversE (s : Survey) (l : ℕ) (C δ ε A : ℝ) : Prop where
  pos : 1 ≤ A
  incoming : C ≤ A
  low : Real.sqrt (1+2*π)*budgetE l*C*C ≤ A
  lowMax : bernsteinE*(1+2*π)*budgetE l*C*C ≤ A
  middle : budgetE l*Real.sqrt (C*C*C) ≤ A
  highMax : bernsteinE*budgetE l*C ≤ A
  gradient : gradientCostE s C C ≤ A
  variation : pathCostE s C δ ≤ A
  weak : budgetE l*C ≤ A
  high : supportCost*highPriceE l ε ≤ A
  high' : highPriceE l ε ≤ A

theorem coversE (s : Survey) (l : ℕ) (C δ ε : ℝ) : ∃ A, CoversE s l C δ ε A := by
  let T : Set ℝ := {1,C,Real.sqrt (1+2*π)*budgetE l*C*C,
    bernsteinE*(1+2*π)*budgetE l*C*C,budgetE l*Real.sqrt (C*C*C),
    bernsteinE*budgetE l*C,gradientCostE s C C,pathCostE s C δ,
    budgetE l*C,supportCost*highPriceE l ε,highPriceE l ε}
  have ht : T.Finite := by unfold T; simp
  obtain ⟨A,hA⟩ := ht.bddAbove
  refine ⟨A,?_⟩
  constructor <;> apply hA <;> simp [T]

variable (d : RayRowsE s S a l C δ) (p : CoversE s l C δ ε A)

def RayRowsE.pack (d : RayRowsE s S a l C δ) (p : CoversE s l C δ ε A) : RayMaps s A :=
  ⟨d.e.read,fun R => (d.q.map l R).project,fun R => (d.q.map l R).eval,
   d.k.enlarge p.incoming⟩

theorem RayRowsE.estimates (hc : 0 < C) : (d.pack p).Estimates := by
  have hz := budgetE_pos l
  have hb := bernsteinE_pos
  have hL := survey_periodE s
  constructor
  · intro w hw
    exact (d.e.bound hc w hw).trans
      (mul_le_mul_of_nonneg_right p.incoming (two_nonneg _ _))
  · intro R hr w hw
    have hp := zero_lt_one.trans_le hr
    have hn := two_nonneg (period s.b) w
    refine (d.q.low_pair l hr (d.e.read w)).1.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right p.low
      (show 0 ≤ R^((1:ℝ)/2)*twoNorm (period s.b) w by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (d.e.bound hc w hw) hc.le) hz.le)
        (by positivity)).trans_eq ?_
    ring
  · intro R hr x w hw
    have hp := zero_lt_one.trans_le hr
    have hn := two_nonneg (period s.b) w
    refine ((d.q.low_pair l hr (d.e.read w)).2 x).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right p.lowMax
      (show 0 ≤ R^((3:ℝ)/2)*twoNorm (period s.b) w by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (d.e.bound hc w hw) hc.le) hz.le)
        (by positivity)).trans_eq ?_
    ring
  · intro R hr w hw ht
    refine (d.q.high_pair l hr (d.high w hw ht)).1.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right p.middle (Real.sqrt_nonneg _))
    rw [mul_assoc (budgetE l),← Real.sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hz.le
    apply Real.sqrt_le_sqrt
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (d.e.bound hc w hw.1) hc.le) (d.high w hw ht).pos).trans_eq ?_
    ring
  · intro R hr x w hw ht
    have hp := zero_lt_one.trans_le hr
    have hg : 0 ≤ gradientOne (period s.b) w :=
      box_nonneg hL.le hw.gradient (fun _ _ => Real.sqrt_nonneg _)
    have hn := two_nonneg (period s.b) w
    change ‖inverseE ((d.q.map l R).op (d.e.read w)) x‖ ≤ _
    rw [d.q.formula l hr,d.derivative R hr x w hw ht]
    exact (d.r.estimate d.e hc hr x hw).trans (mul_le_mul_of_nonneg_right p.gradient
      (by positivity))
  intro R hr x w hw ht
  have hp := zero_lt_one.trans_le hr
  have hn : 0 ≤ sobOne (period s.b) w := Real.sqrt_nonneg _
  refine ((d.q.high_pair l hr (d.high w hw ht)).2 x).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.highMax (by positivity))
  exact le_of_eq (by ring)

theorem RayRowsE.onPair (hs : s.Valid S) (ha : a ∈ S) (hb : b ∈ S) (hc : 0 < C)
    (hd : 0 < δ) (hr : S ⊆ regular l β ε) (hβ : 0 < β) (ht : β ≤ 1) (he : 0 ≤ ε) :
    (d.pack p).OnPair a b ((l:ℝ)+β) := by
  obtain ⟨g,hg,hg',hval,hcost⟩ := d.path.variation hs ha hb hc hd
  obtain ⟨G,hG,hf⟩ := d.split b hb
  have hx : 0 ≤ energyError a b := norm_nonneg _
  have hh := weak_nonneg a b
  refine ⟨⟨g,hg,hg',hval,hcost.trans
    (mul_le_mul_of_nonneg_right p.variation (by positivity))⟩,?_,?_,?_⟩
  · intro R hR x
    change inverseE ((d.q.map l R).op (datum s a b)) x = s.response a b (d.k.test R x)
    rw [d.q.formula l hR,d.convolution b hb R hR]
  · intro R hR
    have hp := zero_lt_one.trans_le hR
    refine (d.q.inverse hR hβ ht he (hr ha) (hr hb) hG hf).1.trans ?_
    rw [mul_add A,mul_add A,← mul_assoc (budgetE l)]
    exact add_le_add (add_le_add (le_mul_of_one_le_left (norm_nonneg _) p.pos)
      (mul_le_mul_of_nonneg_right p.weak hh)) (mul_le_mul_of_nonneg_right p.high (by positivity))
  intro R hR M hm hM
  have hp := zero_lt_one.trans_le hR
  have hA := zero_lt_one.trans_le p.pos
  apply uniform_of_pointwise (by positivity)
  intro x
  rw [show ‖mediumDifference a b x‖ = |a.n x-b.n x| from
    (Complex.ofRealLI.norm_map _).trans (Real.norm_eq_abs _)]
  refine ((d.q.inverse hR hβ ht he (hr ha) (hr hb) hG hf).2 x).trans ?_
  rw [mul_add A,mul_add A]
  refine add_le_add (add_le_add ((hM x).trans (le_mul_of_one_le_left hm p.pos)) ?_)
    (mul_le_mul_of_nonneg_right p.high' (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.highMax (by positivity))
  exact le_of_eq (by ring)

def RayIngredientsE (s : Survey) (S : Set Medium) (l : ℕ) :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ a ∈ S, Nonempty (RayRowsE s S a l C δ)

theorem rayAnalysisE (hs : s.Valid S) (hr : S ⊆ regular l β ε)
    (hβ : 0 < β) (ht : β ≤ 1) (he : 0 ≤ ε) (h : RayIngredientsE s S l) :
    RayAnalysis s S ((l:ℝ)+β) := by
  obtain ⟨C,δ,hc,hd,hrows⟩ := h
  obtain ⟨A,p⟩ := coversE s l C δ ε
  refine ⟨A,zero_lt_one.trans_le p.pos,?_⟩
  intro a ha
  obtain ⟨q⟩ := hrows a ha
  exact ⟨q.pack p,q.estimates p hc,fun b hb => q.onPair p hs ha hb hc hd hr hβ ht he⟩

end Helmholtz.Simple.Upper
end
