import InxPhaseTable

/-!
TeX 2460–2482. A projected patch map need agree with the original
contrast only on the chosen incident field and on outputs of the
separate, admissible patch sources. No extension to other cones is
used for the physical product. This distinction allows one and the
same actual G and Q to be used for all three channels.
-/
noncomputable section
open Finset

namespace Helmholtz.Instability.PatchChain
open Helmholtz.Instability.OffAxis
variable {E W H : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H]
  {P : ℕ → E →ₗ[ℂ] W} {J : ℕ → W →ₗ[ℂ] E}
  {G Q : Op E} {C D U V : Op W} {m : ℕ} {u : E} {σ : ℕ → ℂ}

def Tracks (Q G : Op E) (u : E) (σ : ℕ → ℂ) (P : ℕ → E →ₗ[ℂ] W)
    (J : ℕ → W →ₗ[ℂ] E) (m : ℕ) :=
  let R := aggregate σ P J m
  Q u = R u ∧ ∀ i < m, ∀ x : W, Q (G (J i x)) = R (G (J i x))

theorem track_power (h : Tracks Q G u σ P J m) (d : ℕ) :
    let R := aggregate σ P J m
    Q (born G Q u d) = R (born G R u d) := by
  let R := aggregate σ P J m
  change Q (born G Q u d) = R (born G R u d)
  induction d with
  | zero => exact h.1
  | succ d ih =>
    have he : R (born G R u d) =
        ∑ i ∈ range m, J i (sources σ P G R u i (d+1)) := source_sum _ _ _ _ _ _ _ _
    rw [born,born,ih,he,map_sum,map_sum,map_sum]
    exact sum_congr rfl (fun i hi ↦ h.2 i (mem_range.mp hi) _)

def orderBy {X : Type*} (r : ℕ) (rev : Bool) (p : ℕ → X) :=
  fun i ↦ p (address r rev i)

theorem address_valid {i r : ℕ} (hi : i < 2^r) (rev : Bool) : address r rev i < 2^r := by
  unfold address
  split <;> omega

theorem reorder (r : ℕ) (rev : Bool) (P : ℕ → E →ₗ[ℂ] W) (J : ℕ → W →ₗ[ℂ] E) :
    aggregate (orderBy r rev (mark r)) (orderBy r rev P) (orderBy r rev J) (2^r) =
      aggregate (mark r) P J (2^r) := by
  cases rev with
  | false => rfl
  | true =>
    let f (i : ℕ) := mark r i • (J i).comp (P i)
    exact sum_range_reflect f (2^r)

/-- The last condition pairs an actual propagated source with the
oppositely directed test field. It is one adjacent equality, and
the complete phase cancellation is derived by induction. -/
theorem channel_cancel (r : ℕ) (rev : Bool) (O : E →ₗ[ℂ] H)
    (h : Tracks Q G u (mark r) P J (2^r))
    (hcd : ∀ x, C (D x)=x) (hdc : ∀ x, D (C x)=x)
    (hu : ∀ x, U (C x)=C (U x)) (hv : ∀ x, V (C x)=C (V x))
    (ht : Consecutive (2^r) C U V G (orderBy r rev P) (orderBy r rev J))
    (h₀ : ∀ i, i+1 < 2^r → P (address r rev (i+1)) u=C (P (address r rev i) u))
    (h₁ : ∀ i, i+1 < 2^r → ∀ x : W,
      O (J (address r rev (i+1)) (C x)) = O (J (address r rev i) x))
    {d : ℕ} (hd : d < 2*r) (ho : d%2=1) :
    O (Q (born G Q u (d-1))) = 0 := by
  let P' := orderBy r rev P
  let J' := orderBy r rev J
  have he : aggregate (mark r) P J (2^r) =
      aggregate (fun i ↦ mark r (address r rev i))
        (normalizeP D P') (normalizeJ C J') (2^r) := by
    rw [aggregate_invariant _ hcd]
    exact (reorder r rev P J).symm
  have hinit : ∀ i < 2^r, normalizeP D P' i u=P' 0 u :=
    initial_transport hdc h₀
  have hend : ∀ i < 2^r, ∀ x, O (normalizeJ C J' i x)= (O.comp (J' 0)) x :=
    terminal_transport O h₁
  have hw : Q (born G Q u (d-1)) =
      aggregate (mark r) P J (2^r) (born G (aggregate (mark r) P J (2^r)) u (d-1)) :=
    track_power h (d-1)
  rw [hw]
  exact chain_cancel he (table ht hdc hu hv) hinit O (O.comp (J' 0)) hend hd ho

#print axioms track_power
#print axioms address_valid
#print axioms reorder
#print axioms channel_cancel

end Helmholtz.Instability.PatchChain
end
