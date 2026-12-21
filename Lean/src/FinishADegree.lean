import FinishAFunctional

/-! Formal Taylor terms in the scalar symbolic calculus.
A composition of order r feeds r momentum derivatives to its
left operand and r position derivatives to its right operand.
Every extra derivative of a product is allocated to one operand.
An adjoint applies r derivatives of each kind to the same operand.
Powers of the undifferentiated reciprocal and scalar derivatives of
the spectral profile enter only the contraction coefficients. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped ContDiff
namespace Helmholtz.StaticConstruction.Standard.Fixed

inductive Tree
  | scalar
  | field
  | input (right : Bool)
  | dual (r : ℕ) (a : Tree)
  | compose (r : ℕ) (a b : Tree)

def Tree.order : Tree → ℕ
  | .scalar | .field | .input _ => 0
  | .dual r a => a.order+r
  | .compose r a b => a.order+b.order+r

def Tree.leaves : Tree → ℕ
  | .scalar => 0
  | .field | .input _ => 1
  | .dual _ a => a.leaves
  | .compose _ a b => a.leaves+b.leaves

/-- The spatial slots of a mixed derivative. They need not be
consecutive and no symmetry of higher derivatives is required. -/
structure Slots where
  n : ℕ
  spatial : Finset (Fin n)
  basis : Fin n → Fin 2

inductive Leaf
  | field (j : ℕ)
  | input (right : Bool) (s : Slots)

def Leaf.space : Leaf → ℕ
  | .field j => j
  | .input _ s => s.spatial.card

def Leaf.count : Leaf → ℕ
  | .field j => j
  | .input _ s => s.n

/-- Leibniz terms of an x,p derivative of a symbolic product.
A scalar factor may depend on momentum, not on position. -/
inductive Allocation : Tree → ℕ → ℕ → List Leaf → Prop
  | scalar (p) : Allocation .scalar 0 p []
  | field (x) : Allocation .field x 0 [.field x]
  | input (right) (s : Slots) :
      Allocation (.input right) s.spatial.card (s.n-s.spatial.card) [.input right s]
  | dual {x p r a d} (h : Allocation a (x+r) (p+r) d) :
      Allocation (.dual r a) x p d
  | compose {i j k l r a b d e}
      (ha : Allocation a i (k+r) d) (hb : Allocation b (j+r) l e) :
      Allocation (.compose r a b) (i+j) (k+l) (d++e)

variable {a : Tree} {x p k j : ℕ} {d : List Leaf}

theorem Allocation.length (h : Allocation a x p d) : d.length = a.leaves := by
  induction h with
  | scalar => rfl
  | field => rfl
  | input => rfl
  | dual _ ih => exact ih
  | compose _ _ ih ik => rw [List.length_append,ih,ik,Tree.leaves]

theorem Allocation.balance (h : Allocation a x p d) :
    (d.map Leaf.space).sum = a.order+x := by
  induction h with
  | scalar => rfl
  | field => simp [Leaf.space,Tree.order]
  | input => simp [Leaf.space,Tree.order]
  | dual _ ih => rw [ih,Tree.order];omega
  | compose _ _ ih ik =>
    rw [List.map_append,List.sum_append,ih,ik,Tree.order]
    omega

theorem Allocation.total (h : Allocation a x p d) :
    (d.map Leaf.count).sum ≤ 2*a.order+x+p := by
  induction h with
  | scalar => simp
  | field => simp [Leaf.count,Tree.order]
  | input _ s => simp [Leaf.count,Tree.order] <;> omega
  | dual _ ih => rw [Tree.order];omega
  | compose _ _ ih ik =>
    rw [List.map_append,List.sum_append,Tree.order];omega

def Leaf.charges : Leaf → List Jet
  | .field 0 => []
  | .field (j+1) => [.metric j]
  | .input _ s =>
    match s.spatial.card with
    | 0 => []
    | j+1 => [.test j]

theorem Leaf.charges_degree (t : Leaf) : (t.charges.map Jet.degree).sum = t.space := by
  cases t with
  | field j => cases j <;> simp [Leaf.charges,Leaf.space,Jet.degree]
  | input b s =>
    cases e : s.spatial.card <;> simp [Leaf.charges,Leaf.space,e,Jet.degree]

def charges (d : List Leaf) := d.flatMap Leaf.charges

theorem charges_degree (d : List Leaf) :
    ((charges d).map Jet.degree).sum = (d.map Leaf.space).sum := by
  induction d with
  | nil => rfl
  | cons t d ih =>
    unfold charges at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,t.charges_degree,
      ih,List.map_cons,List.sum_cons]

theorem Allocation.grading (h : Allocation a x p d) (hk : x+p = k) (hj : a.order = j) :
    j ≤ ((charges d).map Jet.degree).sum ∧ ((charges d).map Jet.degree).sum ≤ j+k := by
  rw [charges_degree,h.balance,hj]
  omega

end Helmholtz.StaticConstruction.Standard.Fixed
end
