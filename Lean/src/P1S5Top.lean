import CoAngularFlow

/-!
Class C. Lemma 5.9, source/main.tex 3093–3099.
At the highest derivative the projection only requires continuity. Keep
this endpoint separately so that no extra generator derivative is lost.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration.MetricPair Finset
set_option maxHeartbeats 1450000

variable {X : Type*} [TopologicalSpace X]

def CJet (x : X → AngularJet) (D : ℕ) :=
  ∀ n r, n+r ≤ D → Continuous (fun t => x t (n,r))

def CData (a : X → GeneratorData) (D : ℕ) :=
  ∀ k l, k+l ≤ D → Continuous (fun t => a t k l)

variable {x : X → AngularJet} {a : X → GeneratorData} {D n r : ℕ}

theorem power_cont (hx : CJet x D) (k : ℕ) (hn : n+r ≤ D) :
    Continuous (fun t => jetPower (x t) k n r) := by
  induction k generalizing n r with
  | zero => simp only [jetPower]; exact continuous_const
  | succ k ih =>
    simp only [jetPower]
    apply continuous_finsetSum
    intro j hj
    apply continuous_finsetSum
    intro l hl
    have hj' := mem_range.mp hj
    have hl' := mem_range.mp hl
    exact (continuous_const.mul (hx j (l+1) (by omega))).mul
      (ih (n:=n-(j+1)) (r:=r-l) (by omega))

theorem field_cont (ha : CData a D) (hx : CJet x D) (hn : n+r ≤ D) :
    Continuous (fun t => vectorField (a t) (x t) (n,r)) := by
  simp only [vectorField]
  apply continuous_finsetSum
  intro k hk
  apply continuous_finsetSum
  intro l hl
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  exact ((continuous_const.mul (ha k l (by omega))).div_const _).mul
    (power_cont hx k (n:=n) (r:=r-l) (by omega))

theorem stage_cont (ha : CData a D) (hx : CJet x D) (l : ℕ) :
    CJet (fun t : X × ℝ => stage (vectorField (a t.1)) l t.2 (x t.1)) D := by
  induction l with
  | zero => exact fun n r hn => (hx n r hn).comp continuous_fst
  | succ l ih =>
    intro n r hn
    simp only [stage]
    have ha' : CData (fun t : X × ℝ => a t.1) D :=
      fun k j hj => (ha k j hj).comp continuous_fst
    apply ((hx n r hn).comp continuous_fst).add
    exact intervalIntegral.continuous_parametric_primitive_of_continuous
      (f:=fun t s => vectorField (a t) (stage (vectorField (a t)) l s (x t)) (n,r))
      (field_cont ha' ih hn)

theorem evolve_cont (ha : CData a D) (hx : CJet x D) (s : ℝ) :
    CJet (fun t => evolve order (vectorField (a t)) s (x t)) D := by
  intro n r hn
  have ht : Continuous (fun t : X => (t,s)) := continuous_id.prodMk continuous_const
  have hu := (stage_cont ha hx (n+1) n r hn).comp ht
  simp only [Function.comp_def] at hu
  unfold evolve order
  exact hu

#print axioms power_cont
#print axioms field_cont
#print axioms stage_cont
#print axioms evolve_cont
end Helmholtz.P1S5Flow
end
