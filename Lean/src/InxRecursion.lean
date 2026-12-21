import InxThue

/-!
TeX 2470–2481. Translate a triangular transition table into the
ordered product. The visits come from the actual powers of GQ.
Neither a path multiplicity code nor a vanishing signed sum is
required as a hypothesis.
-/
noncomputable section
open Finset

namespace Helmholtz.Instability.PatchChain
open Helmholtz.Instability.OffAxis

variable {E W H : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H]

def sumAt (Y : ℕ → ℕ → W) (m d : ℕ) := ∑ i ∈ range m, Y i d
def state (q : W) (Y : ℕ → ℕ → W) (m d : ℕ) :=
  ((initial q d).1,sumAt Y m d)

def Triangular (U V : Op W) (σ : ℕ → ℂ) (q : W) (Y : ℕ → ℕ → W) (m : ℕ) :=
  ∀ i < m, Y i 0 = 0 ∧ ∀ j : ℕ,
    Y i (j+1) = σ i • ((initial q j).1 + V (sumAt Y i j) + U (Y i j))

theorem accumulated {U V : Op W} {σ : ℕ → ℂ} {q : W} {Y : ℕ → ℕ → W} {m : ℕ}
    (h : Triangular U V σ q Y m) :
    product U V σ m (initial q) = state q Y m := by
  induction m with
  | zero =>
    funext d
    simp [product,state,sumAt,initial]
  | succ m ih =>
    have h₀ := h m (Nat.lt_succ_self _)
    have h₁ : contribution U V (σ m) (state q Y m) = Y m := by
      funext d
      induction d with
      | zero => exact h₀.1.symm
      | succ d ih => rw [contribution,ih,h₀.2 d]; rfl
    rw [product,Module.End.mul_apply,ih (fun i hi ↦ h i (by omega))]
    funext d
    rw [cell_value,h₁]
    simp [state,sumAt,sum_range_succ]

def transfer (U V : Op W) (i j : ℕ) (x : W) :=
  if j < i then V x else if j = i then U x else 0

theorem transfer_sum (U V : Op W) {i m : ℕ} (hi : i < m) (x : ℕ → W) :
    (∑ j ∈ range m, transfer U V i j (x j)) =
      V (∑ j ∈ range i, x j) + U (x i) := by
  have he : ∑ j ∈ range m, transfer U V i j (x j) =
      ∑ j ∈ range (i+1), transfer U V i j (x j) := by
    symm
    refine sum_subset (range_mono hi) ?_
    intro j _ hj
    rw [mem_range] at hj
    simp [transfer,show ¬ j < i by omega,show j ≠ i by omega]
  rw [he,sum_range_succ,show transfer U V i i (x i) = U (x i) by simp [transfer],map_sum]
  refine congrArg (· + U (x i)) (sum_congr rfl ?_)
  intro j hj
  rw [transfer,if_pos (mem_range.mp hj)]

def aggregate (σ : ℕ → ℂ) (P : ℕ → E →ₗ[ℂ] W) (J : ℕ → W →ₗ[ℂ] E) (m : ℕ) : Op E :=
  ∑ i ∈ range m, σ i • (J i).comp (P i)

def sources (σ : ℕ → ℂ) (P : ℕ → E →ₗ[ℂ] W) (G Q : Op E) (u : E)
    (i : ℕ) : ℕ → W
  | 0 => 0
  | d+1 => σ i • P i (born G Q u d)

theorem source_sum (σ : ℕ → ℂ) (P : ℕ → E →ₗ[ℂ] W) (J : ℕ → W →ₗ[ℂ] E)
    (m : ℕ) (G Q : Op E) (u : E) (d : ℕ) :
    aggregate σ P J m (born G Q u d) =
      ∑ i ∈ range m, J i (sources σ P G Q u i (d+1)) := by
  simp only [aggregate,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    sources,map_smul]

variable {σ : ℕ → ℂ} {P : ℕ → E →ₗ[ℂ] W} {J : ℕ → W →ₗ[ℂ] E}
  {G Q : Op E} {U V : Op W} {m : ℕ} {u : E} {q : W}

def Table (P : ℕ → E →ₗ[ℂ] W) (J : ℕ → W →ₗ[ℂ] E)
    (G : Op E) (U V : Op W) (m : ℕ) : Prop :=
  ∀ i < m, ∀ j < m, ∀ x : W, P i (G (J j x)) = transfer U V i j x

theorem system_of_table (he : Q = aggregate σ P J m) (ht : Table P J G U V m)
    (hq : ∀ i < m, P i u=q) : Triangular U V σ q (sources σ P G Q u) m := by
  intro i hi
  refine ⟨rfl,?_⟩
  intro d
  rw [sources]
  cases d with
  | zero => simp [initial,sumAt,sources,born,hq i hi]
  | succ d =>
    have h₀ : Q (born G Q u d) = ∑ j ∈ range m, J j (sources σ P G Q u j (d+1)) := by
      exact (congrArg (fun M : Op E ↦ M (born G Q u d)) he).trans
        (source_sum σ P J m G Q u d)
    have h₁ : P i (born G Q u (d+1)) =
        ∑ j ∈ range m, transfer U V i j (sources σ P G Q u j (d+1)) := by
      rw [born,h₀,map_sum,map_sum]
      refine sum_congr rfl ?_
      intro j hj
      exact ht i hi j (mem_range.mp hj) _
    rw [h₁,transfer_sum U V hi]
    simp only [initial,Nat.succ_ne_zero,if_false,zero_add,sumAt]

theorem chain_cancel {r : ℕ} {rev : Bool}
    (he : Q = aggregate (fun i ↦ mark r (address r rev i)) P J (2^r))
    (ht : Table P J G U V (2^r)) (hq : ∀ i < 2^r, P i u=q)
    (O : E →ₗ[ℂ] H) (Z : W →ₗ[ℂ] H) (ho : ∀ i < 2^r, ∀ x : W, O (J i x)=Z x)
    {d : ℕ} (hd : d < 2*r) (hodd : d%2=1) :
    O (Q (born G Q u (d-1))) = 0 := by
  let σ := fun i ↦ mark r (address r rev i)
  let Y := sources σ P G Q u
  have hs := accumulated (system_of_table he ht hq)
  have h₀ := ordered_cancellation U V r rev q (by omega : d < 2*r+1) hodd
  rw [hs] at h₀
  have hsum : sumAt Y (2^r) d = 0 := congrArg Prod.snd h₀
  have h₁ : Q (born G Q u (d-1)) = ∑ j ∈ range (2^r), J j (Y j d) := by
    have h := source_sum σ P J (2^r) G Q u (d-1)
    rw [show d-1+1=d by omega] at h
    exact (congrArg (fun M : Op E ↦ M (born G Q u (d-1))) he).trans h
  rw [h₁,map_sum]
  calc
    _ = ∑ j ∈ range (2^r), Z (Y j d) :=
      sum_congr rfl (fun j hj ↦ ho j (mem_range.mp hj) _)
    _ = Z (sumAt Y (2^r) d) := (map_sum _ _ _).symm
    _ = 0 := by rw [hsum,map_zero]

#print axioms accumulated
#print axioms transfer_sum
#print axioms source_sum
#print axioms system_of_table
#print axioms chain_cancel

end Helmholtz.Instability.PatchChain
end
