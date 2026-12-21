import FinishADegree

/-! The physical symbol is differentiated on arbitrary coordinate
slots after dilation. We prove the power of the spatial dilation
for each component before summing the formal Taylor coefficients. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {h c C B M : ℝ} {s : Slots} {a b : Pair → ℝ} {m : ℝ → Plane → ℝ}
  {z : Pair} {N j : ℕ}

def Slots.axis (s : Slots) (i : Fin s.n) : Pair :=
  let e : Plane := EuclideanSpace.single (s.basis i) 1
  if i ∈ s.spatial then (e,0) else (0,e)

theorem Slots.length (s : Slots) (r : InRange h) (i : Fin s.n) :
    ‖scalePhase h (s.axis i)‖ = if i ∈ s.spatial then unit h else 1 := by
  have hu := (unit_pos r.1).le
  by_cases hi : i ∈ s.spatial <;>
    simp [Slots.axis,scalePhase_apply,hi,Prod.norm_def,norm_smul,PiLp.norm_single,
      Real.norm_of_nonneg hu,hu]

theorem Slots.product (s : Slots) (r : InRange h) :
    (∏ i, ‖scalePhase h (s.axis i)‖) = unit h ^ s.spatial.card := by
  simp_rw [s.length r]
  have hu : Finset.univ.filter (fun i => i ∈ s.spatial) = s.spatial := by
    ext i
    simp
  rw [← Finset.prod_filter,hu,Finset.prod_const]

def Slots.amount (s : Slots) (a : Pair → ℝ) (h : ℝ) (z : Pair) :=
  ‖iteratedFDeriv ℝ s.n (a ∘ scalePhase h) z s.axis‖

theorem Slots.bound (s : Slots) (r : InRange h) (ha : ContDiff ℝ ∞ a)
    (hu : FixedJets N B a) (hj : s.n ≤ N) (z : Pair) :
    s.amount a h z ≤ B * unit h ^ s.spatial.card := by
  rw [Slots.amount,(scalePhase h).iteratedFDeriv_comp_right
    (contDiff_infty.mp ha s.n) z le_rfl]
  have hp := (iteratedFDeriv ℝ s.n a (scalePhase h z)).le_opNorm
    (fun i => scalePhase h (s.axis i))
  rw [s.product r] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (hu _ hj _)
    (pow_nonneg (unit_pos r.1).le _))

def Leaf.amount (m : ℝ → Plane → ℝ) (a b : Pair → ℝ) (h : ℝ) (z : Pair) : Leaf → ℝ
  | .field j => ‖iteratedFDeriv ℝ j (P1S4Local.zoom (m h) 0 (unit h)) z.1‖
  | .input right s => s.amount (if right then b else a) h z

structure Bounds (m : ℝ → Plane → ℝ) (a b : Pair → ℝ) (h B : ℝ) (N : ℕ) : Prop where
  size : 1 ≤ B
  metric : ∀ x, ‖m h x‖ ≤ B
  left : ContDiff ℝ ∞ a
  right : ContDiff ℝ ∞ b
  first : FixedJets N B a
  second : FixedJets N B b

theorem Leaf.nonneg (l : Leaf) :
    0 ≤ l.amount m a b h z := by
  cases l <;> exact norm_nonneg _

theorem Leaf.bound (l : Leaf) (r : InRange h) (p : Bounds m a b h B N)
    (hu : l.count ≤ N) (z : Pair) :
    l.amount m a b h z ≤ B * (l.charges.map (Jet.size m h z)).prod := by
  cases l with
  | field j =>
    cases j with
    | zero =>
      rw [Leaf.amount,norm_iteratedFDeriv_zero,Leaf.charges,List.map_nil,List.prod_nil,mul_one]
      exact p.metric _
    | succ j =>
      simp only [Leaf.amount,Leaf.charges,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one,Jet.size]
      exact le_mul_of_one_le_left (norm_nonneg _) p.size
  | input right s =>
    have he : (Leaf.input right s).amount m a b h z ≤ B * unit h ^ s.spatial.card := by
      cases right
      · exact s.bound r p.left p.first hu z
      · exact s.bound r p.right p.second hu z
    apply he.trans_eq
    cases e : s.spatial.card <;> simp [Leaf.charges,e,Jet.size]

def size (m : ℝ → Plane → ℝ) (a b : Pair → ℝ) (h : ℝ) (z : Pair) (d : List Leaf) :=
  (d.map (Leaf.amount m a b h z)).prod

theorem size_nonneg (d : List Leaf) : 0 ≤ size m a b h z d := by
  induction d with
  | nil => exact zero_le_one
  | cons l d ih => exact mul_nonneg l.nonneg ih

theorem size_bound (r : InRange h) (p : Bounds m a b h B N) (z : Pair)
    (d : List Leaf) (hd : (d.map Leaf.count).sum ≤ N) :
    size m a b h z d ≤ B^d.length * ((charges d).map (Jet.size m h z)).prod := by
  induction d with
  | nil => simp [size,charges]
  | cons l d ih =>
    rw [List.map_cons,List.sum_cons] at hd
    have hc := l.bound r p (show l.count ≤ N by omega) z
    have ht := ih (show (d.map Leaf.count).sum ≤ N by omega)
    have hp := (l.nonneg (m:=m) (h:=h) (a:=a) (b:=b) (z:=z)).trans hc
    apply (mul_le_mul hc ht (size_nonneg d) hp).trans_eq
    unfold charges
    rw [List.length_cons,pow_succ,List.flatMap_cons,List.map_append,List.prod_append]
    ring

end Helmholtz.StaticConstruction.Standard.Fixed
end
