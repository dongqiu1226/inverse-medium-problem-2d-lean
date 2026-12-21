import Helmholtz.P1S4Motion
import Helmholtz.P1S4TimeSymbol

/-! Lemma 4.2, C. The operator version of a localized sharp
Gårding estimate. Localization here is needed to arbitrary order
but the commutator and positivity bounds only to first order. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped InnerProduct
namespace Helmholtz.P1S4Test

variable {D Z P : Op} {ε δ : ℝ}

theorem form_sub (D Z : Op) (u : State) : form (D-Z) u = form D u - form Z u := by
  simp only [form,sub_apply,inner_sub_right,Complex.sub_re]

theorem form_const (ε : ℝ) (u : State) : form ((ε:ℂ) • (1:Op)) u = ε * ‖u‖^2 := by
  change (inner ℂ u ((ε:ℂ) • u)).re = _
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  change ((ε:ℂ) * (‖u‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem localized_form (he : 0 ≤ ε)
    (hcomm : ‖D - Z‖ ≤ ε/2) (hgarding : ∀ u, form Z u ≤ ε/2 * ‖u‖^2)
    (hloc : ‖D - P†*D*P‖ ≤ δ) :
    Residual D P ε δ := by
  let F := (ε:ℂ) • (1:Op)
  refine ⟨F,D-P†*D*P,P†*(F-D)*P,?_,?_,hloc,?_⟩
  · rw [mul_sub,sub_mul]
    abel
  · unfold F
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg he]
    refine mul_le_of_le_one_right he ?_
    apply opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact le_rfl
  intro u
  rw [form_local,form_sub,form_const]
  have hm := (form_le (D-Z) (P u)).trans (mul_le_mul_of_nonneg_right hcomm (sq_nonneg _))
  rw [form_sub] at hm
  linarith [hgarding (P u)]

#print axioms form_sub
#print axioms form_const
#print axioms localized_form
end Helmholtz.P1S4Test
end

/-! Lemma 4.2, C. This interface uses physical left quantization
and the genuine directional derivative of the squared symbol.
It has no free operator-valued family and no evolved states. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps
open scoped InnerProduct
namespace Helmholtz.P1S4Test

def principal (a : ℝ → Pair → ℝ) (W : Pair → Pair) (t s : ℝ) (z : Pair) :=
  directional a s z (signed t (W z))

def derivativeOp (h t : ℝ) (Q : Op) (a : ℝ → Pair → ℝ) (s : ℝ) :=
  drift (gram (action h (a s))) (gramJet h a s) (generator Q (speed h t))

structure Products (X Y Q : Op) (x y : Pair) (W : Pair → Pair)
    (A : ℕ → ℝ → Pair → ℝ) (t d h C M : ℝ) : Prop where
  finish : (∀ z, ‖z-x‖ ≤ d^2 → A (order M) (duration t d) z = 1) →
    ‖X - X * action h (A (order M) (duration t d))‖ ≤ C*h^M
  start : ∀ i < order M, (∀ z, ‖z-y‖ ≤ d^2 → A (i+1) 0 z = 0) →
    ‖action h (A (i+1) 0) * Y‖ ≤ C*small h M
  commutator : ∀ i < order M, ∀ s ∈ Ioo 0 (duration t d),
    ‖derivativeOp h t Q (A (i+1)) s - action h (principal (A (i+1)) W t s)‖ ≤
      C*P1S4Moving.gap h/2
  garding : ∀ i < order M, ∀ s ∈ Ioo 0 (duration t d),
    (∀ z, principal (A (i+1)) W t s z ≤ 0) →
    ∀ u, form (action h (principal (A (i+1)) W t s)) u ≤ C*P1S4Moving.gap h/2 * ‖u‖^2
  nested : ∀ i < order M, ∀ s ∈ Ioo 0 (duration t d),
    (∀ z, A (i+1) s z ≠ 0 → A i s z = 1) →
    let D := derivativeOp h t Q (A (i+1)) s
    let P := action h (A i s)
    ‖D - P†*D*P‖ ≤ C*small h M

variable {X Y Q : Op} {x y : Pair} {W V : Pair → Pair}
    {t d h C M σ : ℝ}

def Products.walls (H : Products X Y Q x y W (tube x V t d σ (order M)) t d h C M)
    (G : Useful x y W t d (order M) (tube x V t d σ (order M)))
    (hd : 0 < d) (hh : 0 < h) (hc : 0 ≤ C)
    (ho : ∀ s ∈ Icc 0 (duration t d), ‖action h (tube x V t d σ (order M) 0 s)‖ ≤ C) :
    Walls X Y Q (speed h t) (duration t d) h C M where
  A := fun i s => action h (tube x V t d σ (order M) i s)
  B := fun i => gramJet h (tube x V t d σ (order M) (i+1))
  outer := ho
  inside := H.finish G.2.2.1
  outside := fun i hi => H.start i hi (G.2.2.2.1 _)
  jet := fun i _ s => tube_gram hd hh x V t σ (order M) (i+1) s
  localize := fun i hi s hs => localized_form (mul_nonneg hc (gap_nonneg hh))
    (H.commutator i hi s hs) (H.garding i hi s hs (G.2.2.2.2.2 _ s (Ioo_subset_Icc_self hs)))
    (H.nested i hi s hs (G.2.2.2.2.1 _ hi s (Ioo_subset_Icc_self hs)))

#print axioms Products.walls
end Helmholtz.P1S4Test
end
