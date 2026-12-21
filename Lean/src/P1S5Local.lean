import P1S5Built

/-!
Class C. Lemma 5.9, source/main.tex 3020–3028, 3093–3103.
Locality in both degree and angular derivative index. Higher derivatives
outside the finite triangular set have no effect on the output.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
set_option maxHeartbeats 1300000

def Agree (n r : ℕ) (x y : AngularJet) :=
  ∀ j < n, ∀ q, j+q ≤ n+r → x (j,q) = y (j,q)

def Local (F : Family) :=
  ∀ a, ∀ ⦃n r : ℕ⦄ ⦃x y : AngularJet⦄, Agree n r x y →
    diff F a x (n,r) = diff F a y (n,r)

variable {n r j q : ℕ} {x y : AngularJet} {F G : Family}

theorem Agree.restrict (he : Agree n r x y) (hj : j ≤ n) (hq : j+q ≤ n+r) :
    Agree j q x y :=
  fun i hi l hl => he i (by omega) l (by omega)

theorem Agree.power (he : Agree n r x y) (k : ℕ) :
    jetPower x k n r = jetPower y k n r := by
  induction k generalizing n r with
  | zero => simp [jetPower]
  | succ k ih =>
    simp only [jetPower]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => ?_
    have hj' := Finset.mem_range.mp hj
    have hl' := Finset.mem_range.mp hl
    rw [he j hj' (l+1) (by omega),
      ih (he.restrict (Nat.sub_le n (j+1)) (q:=r-l) (by omega))]

theorem Agree.field (he : Agree n r x y) (a : GeneratorData) :
    vectorField a x (n,r) = vectorField a y (n,r) := by
  simp only [vectorField]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [(he.restrict le_rfl (q:=r-l) (by omega)).power k]

theorem Agree.stage (he : Agree n r x y) (a : GeneratorData) (l : ℕ) (s : ℝ) :
    Agree n r (MetricPair.stage (vectorField a) l s x)
      (MetricPair.stage (vectorField a) l s y) := by
  induction l generalizing s with
  | zero => exact he
  | succ l ih =>
    intro j hj q hq
    simp only [MetricPair.stage,he j hj q hq]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    exact ((ih t).restrict hj.le hq).field a

theorem evolve_local (s : ℝ) : Local (fun a => evolve order (vectorField a) s) := by
  intro a n r x y he
  simp only [diff,evolve,order,stage,add_sub_cancel_left]
  apply intervalIntegral.integral_congr
  intro t _
  exact (he.stage a n t).field a

theorem Local.agree (hf : Local F) (a : GeneratorData) (he : Agree n r x y) :
    Agree n r (F a x) (F a y) := by
  intro j hj q hq
  have hh := hf a (he.restrict hj.le hq)
  unfold diff at hh
  rw [he j hj q hq] at hh
  linear_combination hh

theorem Local.comp (hf : Local F) (hg : Local G) : Local (fun a x => F a (G a x)) := by
  intro a n r x y he
  have h := hf a (hg.agree a he)
  have k := hg a he
  unfold diff at *
  linear_combination h + k

theorem Local.bar (hf : Local F) : Local (fun a => F (barData a)) := by
  intro a n r x y he
  exact hf (barData a) he

#print axioms Agree.restrict
#print axioms Agree.power
#print axioms Agree.field
#print axioms Agree.stage
#print axioms evolve_local
#print axioms Local.agree
#print axioms Local.comp
#print axioms Local.bar
end Helmholtz.P1S5Flow
end
