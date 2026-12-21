import InxSignOrder

/-!
Paper 2471–2480. A cell remembers two independent operators:
U for consecutive occurrences of the current patch and V for a
strict change of patch. The input component is unchanged and only
the accumulated source component is updated.
-/
noncomputable section

namespace Helmholtz.Instability.PatchChain
open Helmholtz.Instability.OffAxis
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

def contribution (U V : Op W) (s : ℂ) (x : Stream W) : ℕ → W
  | 0 => 0
  | j+1 => s • ((x j).1 + V (x j).2 + U (contribution U V s x j))

theorem contribution_add (U V : Op W) (s : ℂ) (x y : Stream W) (j : ℕ) :
    contribution U V s (x+y) j = contribution U V s x j + contribution U V s y j := by
  induction j with
  | zero => simp [contribution]
  | succ j ih =>
    simp only [contribution,ih,Pi.add_apply,Prod.fst_add,Prod.snd_add,map_add,smul_add]
    abel

theorem contribution_smul (U V : Op W) (s a : ℂ) (x : Stream W) (j : ℕ) :
    contribution U V s (a • x) j = a • contribution U V s x j := by
  induction j with
  | zero => simp [contribution]
  | succ j ih =>
    simp only [contribution,ih,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,
      map_smul,smul_add,smul_comm s a]

def cell (U V : Op W) (s : ℂ) : Op (Stream W) where
  toFun x j := ((x j).1,(x j).2 + contribution U V s x j)
  map_add' x y := by
    funext j
    ext <;> simp [contribution_add,add_assoc,add_left_comm]
  map_smul' a x := by
    funext j
    ext <;> simp [contribution_smul,smul_add]

theorem cell_value (U V : Op W) (s : ℂ) (x : Stream W) (j : ℕ) :
    cell U V s x j = ((x j).1,(x j).2 + contribution U V s x j) := rfl

theorem cell_diff (U V : Op W) (s : ℂ) (x : Stream W) (j : ℕ) :
    (cell U V s - 1) x j = (0,contribution U V s x j) := by
  ext <;> simp [cell_value]

theorem initial_vanish (U V : Op W) (s : ℂ) {n : ℕ} {x : Stream W}
    (h : Silent n x) {j : ℕ} (hj : j ≤ n) : contribution U V s x j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [contribution,ih (by omega),h j hj]
    simp

theorem first_order (U V : Op W) (s : ℂ) : Raises 1 (cell U V s-1) := by
  intro n x h i hi
  rw [cell_diff,initial_vanish U V s h (by omega)]
  rfl

theorem first_pair (U V : Op W) (s : ℂ) : Balanced 0 (cell U V s) (cell U V (-s)) := by
  have h₀ := first_order U V s
  have h₁ := first_order U V (-s)
  refine ⟨h₀,h₁,?_,?_⟩
  · rw [show cell U V s + cell U V (-s) - (1+1) =
      (cell U V s-1)+(cell U V (-s)-1) by abel]
    intro n x hx j hj
    rw [LinearMap.add_apply,Pi.add_apply,cell_diff,cell_diff]
    by_cases hu : j ≤ n
    · rw [initial_vanish U V s hx hu,initial_vanish U V (-s) hx hu]
      simp
    · rw [show j=n+1 by omega,contribution,contribution,
        initial_vanish U V s hx le_rfl,initial_vanish U V (-s) hx le_rfl]
      simp
      abel
  · rw [show cell U V s-cell U V (-s) =
      (cell U V s-1)-(cell U V (-s)-1) by abel]
    exact h₀.sub h₁

def flip (x : Stream W) (j : ℕ) := (-1:ℂ)^j • x j

theorem contribution_flip (U V : Op W) (s : ℂ) (x : Stream W) (j : ℕ) :
    contribution U V (-s) (flip x) j = (-1:ℂ)^j • contribution U V s x j := by
  induction j with
  | zero => simp [contribution]
  | succ j ih =>
    rw [contribution,ih,contribution]
    simp only [flip,Prod.smul_fst,Prod.smul_snd,map_smul,pow_succ,smul_add,smul_smul]
    module

theorem cell_flip (U V : Op W) (s : ℂ) (x : Stream W) :
    cell U V (-s) (flip x) = flip (cell U V s x) := by
  funext j
  rw [cell_value,contribution_flip]
  ext <;> simp [flip,cell_value,smul_add]

theorem fold_flip (U V : Op W) (r : ℕ) (s : ℂ) (x : Stream W) :
    fold (cell U V) r (-s) (flip x) = flip (fold (cell U V) r s x) := by
  induction r generalizing s x with
  | zero => exact cell_flip U V s x
  | succ r ih =>
    rw [fold,fold,Module.End.mul_apply,Module.End.mul_apply,ih s,ih (-s)]

def initial (q : W) (j : ℕ) : W × W := (if j=0 then q else 0,0)

theorem initial_flip (q : W) : flip (initial q) = initial q := by
  funext j
  by_cases hj : j=0
  · simp [hj,initial,flip]
  · simp [initial,flip,hj]

theorem fold_cancellation (U V : Op W) (r : ℕ) (s : ℂ) (q : W)
    {d : ℕ} (hd : d < 2*r+1) (ho : d%2=1) :
    fold (cell U V) r s (initial q) d = 0 := by
  have hx : Silent 0 (initial q) := by intro _ h; omega
  have he := (recursive_order (cell U V) (first_pair U V) r s).2.2.2
    0 (initial q) hx d (by omega)
  rw [LinearMap.sub_apply,Pi.sub_apply] at he
  have hflip := fold_flip U V r s (initial q)
  rw [initial_flip] at hflip
  have hp : (-1:ℂ)^d = -1 := by
    rw [show d=2*(d/2)+1 by omega,pow_succ,pow_mul]
    norm_num
  rw [hflip,flip,hp,neg_one_smul,sub_neg_eq_add] at he
  exact twice_zero he

#print axioms contribution_add
#print axioms contribution_smul
#print axioms cell_value
#print axioms cell_diff
#print axioms initial_vanish
#print axioms first_order
#print axioms first_pair
#print axioms contribution_flip
#print axioms cell_flip
#print axioms fold_flip
#print axioms initial_flip
#print axioms fold_cancellation

end Helmholtz.Instability.PatchChain
end
