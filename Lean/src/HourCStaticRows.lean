import HourCStaticProduction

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


theorem Along.forall_lt {n : ℕ} {P : ℕ → ℝ → ℝ → Prop}
    (g : ∀ i < n, Along σ (P i)) :
    Along σ (fun E h => ∀ i < n, P i E h) := by
  have he : ∀ i : Fin n, Along σ (P i.val) := fun i => g _ i.isLt
  filter_upwards [eventually_all.mpr he] with E hE
  filter_upwards [eventually_all.mpr hE] with l hl i hi
  exact hl ⟨i,hi⟩

def Row (A P : Family) (p : Program χ) (m : ℝ → Plane → ℝ) (N : ℕ) (E h : ℝ) :=
  Main A p m E h ∧ Interior A P p m N E h

def Rows (A : ℕ → Family) (p : Program χ) (m : ℝ → Plane → ℝ) (N : ℕ) (E h : ℝ) :=
  ∀ i < order N, Row (A (i+1)) (A i) p m N E h

theorem rows (ref : ClassicalRules) (hm : Smoothing m) (hl : Limit m σ a)
    (p : Program χ) (A : ℕ → Family) (N : ℕ) : Along σ (Rows A p m N) := by
  apply Along.forall_lt (n:=order N) (P:=fun i => Row (A (i+1)) (A i) p m N)
  intro i hi
  filter_upwards [main ref hm hl p (A (i+1)),
    StaticConstruction.nested ref.locality bounded_tests hm hl p (A (i+1)) (A i) N]
    with E h₁ h₂
  exact h₁.and h₂

structure Step (D P : Op) (F : Pair → ℝ) (H : Prop) (E h : ℝ) (N : ℕ) : Prop where
  commute : ‖D-action h F‖ ≤ E*P1S4Moving.gap h/2
  upper : (∀ z, F z ≤ 0) → ∀ u, form (action h F) u ≤ E*P1S4Moving.gap h/2*‖u‖^2
  nest : H → ‖D-P†*D*P‖ ≤ E*small h N

theorem Row.step {A P : Family} {θ : Param} (g : Row A P p m N E h)
    (hA : A.Region θ s) (hP : P.Region θ s) (t : ℝ) :
    Step (production (A.quant h θ s) (A.rate h θ s) (clockOp m p h) h t)
      (P.quant h θ s) (principal (A.test θ) (clockField p (m h)) t s)
      (∀ z, A.test θ s z ≠ 0 → P.test θ s z = 1) E h N :=
  ⟨(g.1 θ s hA t).1,(g.1 θ s hA t).2,fun he => g.2 θ s hA θ s hP he t⟩

theorem inner_step {x : Pair} {C : ℝ}
    (hl : Limit m σ a) (hd : 0 < d) (hu : d ≤ 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hx : x ∈ K) (hC : ‖Hamilton a x‖+12 ≤ C)
    (hh : 0 < h) (ha : ∀ z, 0 < m h z) (hb : Band K (m h) U ε d C)
    (hp : ∀ (a : Plane → ℝ) (z : Pair), 0 < a z.1 → level a z ∈ U →
      clockField p a z = Hamilton a z)
    (g : Rows (innerFamily x (Hamilton a x) hd v (order N)) p m N E h)
    (hi : i < order N) (hs : s ∈ Ioo 0 (duration t d)) :
    let A := tube x (Hamilton a) t d v (order N)
    Step (derivativeOp h t (clockOp m p h) (A (i+1)) s)
      (action h (A i s)) (principal (A (i+1)) (Hamilton (m h)) t s)
      (∀ z, A (i+1) s z ≠ 0 → A i s z = 1) E h N := by
  intro A
  let G := innerFamily x (Hamilton a x) hd v (order N)
  let θ := node (Hamilton a) x t d
  have h₀ : s ∈ Icc 0 (duration t d) := ⟨hs.1.le,hs.2.le⟩
  have hG (j) : (G j).Region θ s := inner_region x (Hamilton a) hd h₀ v _ j
  have hJ : gramJet h (A (i+1)) s =
      jetGram ((G (i+1)).quant h θ s) ((G (i+1)).rate h θ s) :=
    (tube_gram hd hh x (Hamilton a) t v _ (i+1) s).unique
      ((G (i+1)).rate_gram hh (hG (i+1)).1 s)
  have hf : principal (A (i+1)) (clockField p (m h)) t s =
      principal (A (i+1)) (Hamilton (m h)) t s :=
    tube_clock hl hd hu hv hx hC ha hb hp h₀
  rw [←hf,derivativeOp,hJ]
  exact (g i hi).step (hG _) (hG _) t

theorem outer_step (hR : 0 < R) (hh : 0 < h)
    (g : Rows (outerFamily hR b T (order N)) p m N E h)
    (hi : i < order N) (hs : s ∈ Ioo 0 T) (t : ℝ) :
    Step (variation (clockOp m p h) t h R b T (order N) (i+1) s)
      (observable h R b T (order N) i s)
      (symbol R b T (order N) (i+1) (clockField p (m h)) t s)
      (∀ z, outside R b T (order N) (i+1) s z ≠ 0 → outside R b T (order N) i s z = 1)
      E h N := by
  let G := outerFamily hR b T (order N)
  have h₀ : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le⟩
  have hG (j) : (G j).Region 0 s := outer_region hR h₀ b _ j
  have hJ : energyJet h R b T (order N) (i+1) s =
      jetGram ((G (i+1)).quant h 0 s) ((G (i+1)).rate h 0 s) :=
    (exterior_gram hh hR b T _ (i+1) s).unique ((G (i+1)).rate_gram hh (hG (i+1)).1 s)
  rw [Helmholtz.P1S4Exterior.variation,hJ]
  exact (g i hi).step (hG _) (hG _) t

#print axioms rows
#print axioms inner_step
#print axioms outer_step
end Helmholtz.StaticConstruction
end
