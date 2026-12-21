import CoAngularFlow
import Helmholtz.P1S5Link

/-!
Class C. Lemma 5.9, source/main.tex 3020–3028, 3093–3099.
The angular array of the nonlinear field really is a derivative array.
Pascal's identity accounts for all terms in the differentiated convolution.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration.MetricPair Finset
set_option maxHeartbeats 1450000

def JetChain (x : ℝ → AngularJet) (D : ℕ) :=
  ∀ n r, n+r < D → ∀ θ, HasDerivAt (fun t => x t (n,r)) (x θ (n,r+1)) θ

def DataChain (a : ℝ → GeneratorData) (D : ℕ) :=
  ∀ k l, k+l < D → ∀ θ, HasDerivAt (fun t => a t k l) (a θ k (l+1)) θ

def TimeChain (x : ℝ → ℝ → AngularJet) (D : ℕ) :=
  ∀ n r, n+r < D →
    Link (fun s θ => x s θ (n,r)) (fun s θ => x s θ (n,r+1))

variable {D n r : ℕ} {x : ℝ → ℝ → AngularJet} {a : ℝ → GeneratorData}

theorem leibniz {f g : ℝ → ℝ → ℕ → ℂ}
    (hf : ∀ i ≤ r, Link (fun s t => f s t i) (fun s t => f s t (i+1)))
    (hg : ∀ i ≤ r, Link (fun s t => g s t i) (fun s t => g s t (i+1))) :
    Link
      (fun s t => ∑ i ∈ range (r+1), (r.choose i : ℂ)*f s t i*g s t (r-i))
      (fun s t => ∑ i ∈ range (r+2), ((r+1).choose i : ℂ)*f s t i*g s t (r+1-i)) := by
  have he (s t : ℝ) := sum_choose_succ_mul (fun i j => f s t i*g s t j) r
  simp only [← mul_assoc,← sum_add_distrib] at he
  simp_rw [he]
  apply Link.sum
  intro i hi
  have hl : i ≤ r := by have := mem_range.mp hi; omega
  simp only [show r+1-i = r-i+1 by omega]
  simpa only [add_comm] using ((hf i hl).scale (r.choose i : ℂ)).mul (hg _ (Nat.sub_le r i))

theorem power_chain (hx : TimeChain x D) (k : ℕ) (hn : n+r < D) :
    Link (fun s t => jetPower (x s t) k n r) (fun s t => jetPower (x s t) k n (r+1)) := by
  induction k generalizing n r with
  | zero =>
    simp only [jetPower,Nat.succ_ne_zero,and_false,if_false]
    exact Link.constant _
  | succ k ih =>
    simp only [jetPower]
    apply Link.sum
    intro j hj
    have hj' := mem_range.mp hj
    apply leibniz (f:=fun s t l => x s t (j,l+1))
      (g:=fun s t q => jetPower (x s t) k (n-(j+1)) q)
    · intro i hi
      exact hx j (i+1) (by omega)
    intro i hi
    exact ih (by omega)

theorem field_chain (ha : DataChain a D) (hx : TimeChain x D) (hn : n+r < D) :
    Link (fun s t => vectorField (a t) (x s t) (n,r))
      (fun s t => vectorField (a t) (x s t) (n,r+1)) := by
  simp only [vectorField]
  apply Link.sum
  intro k hk
  have hk' := mem_range.mp hk
  simp only [mul_div_assoc]
  apply leibniz (f:=fun _ t l => a t k l/k.factorial)
    (g:=fun s t q => jetPower (x s t) k n q)
  · intro i hi
    exact Link.static (fun θ => (ha k i (by omega) θ).div_const _)
  intro i hi
  exact power_chain hx k (by omega)

theorem stage_chain {y : ℝ → AngularJet} (ha : DataChain a D) (hy : JetChain y D) (l : ℕ) :
    TimeChain (fun s t => stage (vectorField (a t)) l s (y t)) D := by
  induction l with
  | zero => exact fun n r hn => Link.static (hy n r hn)
  | succ l ih =>
    intro n r hn
    simp only [stage]
    exact (Link.static (hy n r hn)).add (field_chain ha ih hn).primitive

theorem evolve_chain {y : ℝ → AngularJet} (ha : DataChain a D) (hy : JetChain y D) (s : ℝ) :
    JetChain (fun t => evolve order (vectorField (a t)) s (y t)) D :=
  fun n r hn θ => (stage_chain ha hy (n+1) n r hn).eval s θ

#print axioms leibniz
#print axioms power_chain
#print axioms field_chain
#print axioms stage_chain
#print axioms evolve_chain
end Helmholtz.P1S5Flow
end
