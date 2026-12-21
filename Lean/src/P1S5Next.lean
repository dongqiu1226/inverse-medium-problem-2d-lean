import P1S5Predecessors
import P1S5Compatible
import P1S5Regular

/-!
Class C. Lemma 5.9, source/main.tex 3050–3058, 3092–3104.
Produce the input to both Fourier projections at the next order
by evaluating the actual triangular transformation on lower orders.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration.MetricPair Real Set Function
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000

def Input (a : ℝ → GeneratorData) (D : ℕ) (h α A τ : ℝ) :=
  Periodic a (2*π) ∧ CData a D ∧ DataChain a D ∧ ∀ θ, Gen (a θ) D h α A τ

def Generates (F : Family) (a : ℝ → GeneratorData) (U : Prefix) (J n : ℕ) :=
  ∀ j < n, ∀ q ≤ retained J j+1, ∀ θ,
    asReal (U j q) θ = diff F (a θ) (lowerJet U j θ) (j,q)

variable {J n D : ℕ} {h α A B τ : ℝ} {U : Prefix} {F : Family}
    {a : ℝ → GeneratorData} {c : ℝ → ℝ}

theorem Input.restrict (ha : Input a D h α A τ) {d : ℕ} (hd : d ≤ D) :
    Input a d h α A τ :=
  ⟨ha.1,fun k l hkl => ha.2.1 k l (hkl.trans hd),
    fun k l hkl => ha.2.2.1 k l (hkl.trans_le hd),
    fun θ k l hkl => ha.2.2.2 θ k l (hkl.trans hd)⟩

theorem make_stack (hf : Preserves F) (hr : Regular F) (hn : n < J)
    (ha : Input a (required J n) h α A τ) (hU : Graded U J n h α B τ) :
    ∃ w : ℕ → Wave, Stack w (retained J n) ∧ ∀ q ≤ retained J n+1, ∀ θ,
      asReal (w q) θ = diff F (a θ) (lowerJet U n θ) (n,q) := by
  let f := fun q θ => diff F (a θ) (lowerJet U n θ) (n,q)
  have hc := lower_cont U n (required J n)
  have hd := hU.chain hn
  have hu : ∀ q ≤ retained J n+1, Periodic (f q) (2*π) := by
    intro q _ θ
    unfold f
    rw [ha.1 θ,lower_periodic U n θ]
  have hv : ∀ q ≤ retained J n+1, Continuous (f q) := by
    intro q hq
    exact ((hr ha.2.1 hc).sub hc) n q (by unfold required; omega)
  have hw : ∀ q ≤ retained J n, ∀ θ, HasDerivAt (f q) (f (q+1) θ) θ := by
    intro q hq
    exact ((hf ha.2.2.1 hd).sub hd) n q (by unfold required; omega)
  obtain ⟨w,h₁,h₂⟩ := descend_stack hu hv hw
  exact ⟨w,h₁,fun q hq θ => congrFun (h₂ q hq) θ⟩

theorem make_bound (hf : Moves (required J n) A F c) (hn : n < J)
    (ha : Input a (required J n) h α A τ) (hU : Graded U J n h α B τ)
    (hh : h ∈ Ioc 0 1) (ht : τ ∈ Icc 0 1) (hb : 0 ≤ B) {w : ℕ → Wave}
    (hw : ∀ q ≤ retained J n+1, ∀ θ,
      asReal (w q) θ = diff F (a θ) (lowerJet U n θ) (n,q)) :
    Size w (retained J n+1) h (weight α n 0+1/2) (c (2*B)*τ) := by
  have hp := hh.1
  have hq := ht.1
  obtain ⟨hc,he⟩ := hf (by positivity : 0 ≤ 2*B)
  intro q hq'
  apply real_bound (by positivity)
  intro θ
  rw [hw q hq' θ]
  refine (he hh ht (ha.2.2.2 θ) (hU.budget hn hp hb ht θ) n q
    (by unfold required; omega)).trans_eq ?_
  rw [show weight α n 0+1/2-(q:ℝ) = weight α n q+1/2 by unfold weight; push_cast; ring]
  ring

#print axioms Input.restrict
#print axioms make_stack
#print axioms make_bound
end Helmholtz.P1S5Flow
end
