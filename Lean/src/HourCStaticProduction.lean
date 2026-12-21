import HourCStaticJets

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


/-- Left product expansion. Z contains the product of both full
symbols at degree zero, common to both multiplication orders.
The h-coefficients are the horizontal and vertical contractions
of the principal differentials. The sign of the latter includes
the minus in the vertical Hamilton component. -/
def FirstProducts (G Q X Y : Op) (h C : ℝ) : Prop :=
  ∃ Z : Op,
    ‖Q*G - (Z - Complex.I • (h • X))‖ ≤ C*unit h*P1S4Moving.gap h^2 ∧
    ‖G*Q - (Z + Complex.I • (h • Y))‖ ≤ C*unit h*P1S4Moving.gap h^2

def StaticBounds (A : Family) (p : Program χ) (m : ℝ → Plane → ℝ) (C h : ℝ) :=
  ∀ θ s, A.Region θ s →
    let W := clockField p (m h)
    let F := A.quant h θ s
    let T := A.timePart θ s
    let X := A.xPart θ s W
    let Y := A.pPart θ s W
    ‖jetGram F (A.rate h θ s) - action h T‖ ≤ C*P1S4Moving.gap h ∧
    FirstProducts (gram F) (clockOp m p h) (action h X) (action h Y) h C ∧
    ∀ r : ℝ, |r| ≤ 1 → (∀ z, (T+r • (X+Y)) z ≤ 0) →
      ∀ u, form (action h (T+r • (X+Y))) u ≤ C*P1S4Moving.gap h*‖u‖^2

/-- [Z] Chapters 4, 8, 14, specialized to dilated symbols.
Only static products, adjoints, smooth functional calculus,
and the sharp Gårding estimate are used here. -/
structure ClassicalRules : Prop where
  locality : Locality
  first : ∀ m, UniformMetric m → ∀ (χ : ℝ → ℝ) (p : Program χ) (A : Family),
    ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), StaticBounds A p m C h

theorem signed_factor (t : ℝ) : |t / (|t|)| ≤ 1 := by
  rw [abs_div,abs_abs]
  by_cases ht : t = 0
  · simp [ht]
  exact (div_self (abs_ne_zero.mpr ht)).le

theorem speed_cancel (hh : 0 < h) (t : ℝ) (X : Op) :
    speed h t • (Complex.I • (Complex.I • (h • X))) = (t / |t|) • X := by
  have he : -(speed h t * h) = t / |t| := by
    rw [speed,div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ hh.ne',neg_div,neg_neg]
  rw [smul_smul Complex.I Complex.I,←sq,Complex.I_sq,neg_one_smul,
    smul_neg,smul_smul,←neg_smul,he]

theorem expand_drift (hh : 0 < h) (G J Q T X Y Z : Op) (t : ℝ) :
    drift G J (generator Q (speed h t)) - (T + (t / |t|) • (X+Y)) =
    (J-T) + speed h t • (Complex.I • (G*Q - (Z + Complex.I • (h • Y)))) -
    speed h t • (Complex.I • (Q*G - (Z - Complex.I • (h • X)))) := by
  simp only [drift,generator,mul_smul_comm,smul_mul_assoc,smul_sub,smul_add,speed_cancel hh]
  abel

theorem FirstProducts.bound {G J Q T X Y : Op} {C : ℝ}
    (hh : 0 < h) (hp : FirstProducts G Q X Y h C) (t : ℝ)
    (hj : ‖J-T‖ ≤ C*P1S4Moving.gap h) :
    ‖drift G J (generator Q (speed h t)) - (T + (t / |t|) • (X+Y))‖ ≤
      3*C*P1S4Moving.gap h := by
  obtain ⟨Z,h₁,h₂⟩ := hp
  have he : C*unit h*P1S4Moving.gap h^2 = C*P1S4Moving.gap h*h := by
    calc
      _ = C*P1S4Moving.gap h*(unit h*P1S4Moving.gap h) := by ring
      _ = _ := by rw [unit_gain hh]
  rw [he] at h₁ h₂
  rw [expand_drift hh G J Q T X Y Z]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hj (paid_generator hh _ t h₂)))
    (paid_generator hh _ t h₁)).trans_eq ?_)
  ring

def Main (A : Family) (p : Program χ) (m : ℝ → Plane → ℝ) (E h : ℝ) :=
  ∀ θ s, A.Region θ s → ∀ t : ℝ,
    let F := principal (A.test θ) (clockField p (m h)) t s
    ‖production (A.quant h θ s) (A.rate h θ s) (clockOp m p h) h t -
      action h F‖ ≤ E*P1S4Moving.gap h/2 ∧
    ((∀ z, F z ≤ 0) → ∀ u, form (action h F) u ≤ E*P1S4Moving.gap h/2*‖u‖^2)

theorem main (ref : ClassicalRules) (hm : Smoothing m) (hl : Limit m σ a)
    (p : Program χ) (A : Family) : Along σ (Main A p m) := by
  obtain ⟨C,hC,h⟩ := ((eventually_ge_atTop (0:ℝ)).and (ref.first _ (dilate_metric hm) χ p A)).exists
  obtain ⟨c,_,hc,_,hb⟩ := hm.1
  filter_upwards [eventually_ge_atTop (6*C)] with E hE
  filter_upwards [large_h hl,hl.1.eventually hb,hl.1.eventually h] with l hh h₁ h₂
  intro θ s hθ t F
  have hs := smooth_clock p h₁.1 (fun x => hc.trans_le (h₁.2 x).1)
  obtain ⟨ht,hg,hu⟩ := h₂ θ s hθ
  have hd : 3*C*P1S4Moving.gap (σ l) ≤ E*P1S4Moving.gap (σ l)/2 :=
    by linarith [mul_le_mul_of_nonneg_right hE (gap_nonneg hh.1)]
  constructor
  · dsimp only [F]
    rw [A.action_split θ hh.1 hθ.1 _ _ hs]
    exact (hg.bound hh.1 t ht).trans hd
  dsimp only [F]
  rw [A.split_principal]
  intro hF u
  refine (hu _ (signed_factor t) hF u).trans (mul_le_mul_of_nonneg_right
    (le_trans ?_ hd) (sq_nonneg _))
  exact mul_le_mul_of_nonneg_right (by linarith) (gap_nonneg hh.1)

#print axioms FirstProducts.bound
#print axioms main
end Helmholtz.StaticConstruction
end
