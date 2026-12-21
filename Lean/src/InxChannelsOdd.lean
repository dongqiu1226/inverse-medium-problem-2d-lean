import InxTracking

/-!
TeX 2460–2482. Telescope the opposite test phase at each adjacent
pair using bilinearity. Sources and tests may be in distinct spaces.
A complex conjugation in the bilinear transport identity would produce
the wrong phase.
-/
noncomputable section

namespace Helmholtz.Instability.PatchChain
open Helmholtz.Instability.OffAxis

variable {E W H X : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup X] [Module ℂ X]

def OppositeTest (m : ℕ) (O : E →ₗ[ℂ] H) (J : ℕ → W →ₗ[ℂ] E) (C : Op W)
    (pair : X →ₗ[ℂ] W →ₗ[ℂ] H) (B : Op X) (test : ℕ → X) : Prop :=
  (∀ i < m, ∀ x : W, O (J i x) = pair (test i) x) ∧
  (∀ i, i+1 < m → B (test (i+1))=test i) ∧
  ∀ y x, pair (B y) x = pair y (C x)

theorem counterphase {m : ℕ} {O : E →ₗ[ℂ] H} {J : ℕ → W →ₗ[ℂ] E} {C : Op W}
    {pair : X →ₗ[ℂ] W →ₗ[ℂ] H} {B : Op X} {test : ℕ → X}
    (ht : OppositeTest m O J C pair B test) (i : ℕ) (hi : i+1 < m) (x : W) :
    O (J (i+1) (C x)) = O (J i x) := by
  rw [ht.1 _ hi,← ht.2.2,ht.2.1 i hi,ht.1 i (by omega)]

/-- These are local analytic duties for a single cone, independent
of the number of Born factors. No coefficient at any order is assumed. -/
structure AxisData (W X : Type*) [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] (r : ℕ) (rev : Bool) (G Q : Op E)
    (u : E) (O : E →ₗ[ℂ] H) where
  P : ℕ → E →ₗ[ℂ] W
  J : ℕ → W →ₗ[ℂ] E
  C : Op W
  D : Op W
  U : Op W
  V : Op W
  pair : X →ₗ[ℂ] W →ₗ[ℂ] H
  B : Op X
  test : ℕ → X
  support : Tracks Q G u (mark r) P J (2^r)
  left : ∀ x, C (D x)=x
  right : ∀ x, D (C x)=x
  diagonal_phase : ∀ x, U (C x)=C (U x)
  strict_phase : ∀ x, V (C x)=C (V x)
  step : Consecutive (2^r) C U V G (orderBy r rev P) (orderBy r rev J)
  incidence : ∀ i, i+1 < 2^r → P (address r rev (i+1)) u=C (P (address r rev i) u)
  receiver : OppositeTest (2^r) O (orderBy r rev J) C pair B test

variable {r d : ℕ} {rev : Bool} {G Q : Op E} {u : E} {O : E →ₗ[ℂ] H}

theorem AxisData.odd (h : AxisData W X r rev G Q u O)
    (hd : d < 2*r) (ho : d%2=1) : O (Q (born G Q u (d-1))) = 0 :=
  channel_cancel r rev O h.support h.left h.right h.diagonal_phase h.strict_phase
    h.step h.incidence (counterphase h.receiver) hd ho

theorem born_add (G Q : Op E) (x y : E) (j : ℕ) :
    born G Q (x+y) j = born G Q x j + born G Q y j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [born,ih,map_add,map_add,born,born]

theorem three_channels {W' X' : Type*} [AddCommGroup W'] [Module ℂ W']
    [AddCommGroup X'] [Module ℂ X'] {uPlus uMinus u₀ : E}
    (hu : u=uPlus+uMinus+u₀)
    (hp : AxisData W X r false G Q uPlus O)
    (hm : AxisData W' X' r true G Q uMinus O)
    (h₀ : O (Q (born G Q u₀ (d-1)))=0)
    (hd : d < 2*r) (ho : d%2=1) : O (Q (born G Q u (d-1))) = 0 := by
  rw [hu,born_add,born_add,map_add,map_add,map_add,map_add,hp.odd hd ho,hm.odd hd ho,
    h₀,zero_add,zero_add]

#print axioms counterphase
#print axioms AxisData.odd
#print axioms born_add
#print axioms three_channels

end Helmholtz.Instability.PatchChain
end
