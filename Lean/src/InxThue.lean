import InxCell

/-!
TeX 2238 and 2471–2480. The array is exactly W₀=(1),
W_{r+1}=(W_r,−W_r). Its reversal is (−1)^r W_r.
The ordered product is evaluated for either traversal direction.
-/
noncomputable section

namespace Helmholtz.Instability.PatchChain
open Helmholtz.Instability.OffAxis

def mark : ℕ → ℕ → ℂ
  | 0,_ => 1
  | r+1,i => if i < 2^r then mark r i else -mark r (i-2^r)

theorem twice_length (r : ℕ) : 2^(r+1) = (2:ℕ)^r + 2^r := by
  rw [pow_succ,mul_two]

theorem lower_half {r i : ℕ} (hi : i < 2^r) : mark (r+1) i = mark r i := by
  rw [mark,if_pos hi]

theorem upper_half (r i : ℕ) : mark (r+1) (2^r+i) = -mark r i := by
  rw [mark,if_neg (by omega),Nat.add_sub_cancel_left]

theorem marks_real (r i : ℕ) : mark r i=1 ∨ mark r i= -1 := by
  induction r generalizing i with
  | zero => exact Or.inl rfl
  | succ r ih =>
    rw [mark]
    split
    · exact ih _
    · rcases ih (i-2^r) with h|h <;> simp [h]

theorem mirror_mark {r i : ℕ} (hi : i < 2^r) :
    mark r (2^r-1-i) = (-1:ℂ)^r * mark r i := by
  induction r generalizing i with
  | zero => simp [mark]
  | succ r ih =>
    rw [twice_length] at hi ⊢
    by_cases h : i < 2^r
    · rw [show 2^r+2^r-1-i=2^r+(2^r-1-i) by omega,upper_half,
        lower_half h,ih h,pow_succ]
      ring
    · let j := i-2^r
      have hj : j < 2^r := by unfold j; omega
      have he : i=2^r+j := by unfold j; omega
      rw [show 2^r+2^r-1-i=2^r-1-j by omega,lower_half (by omega),
        he,upper_half,ih hj,pow_succ]
      ring

def address (r : ℕ) (rev : Bool) (j : ℕ) :=
  if rev then 2^r-1-j else j

def firstSign (r : ℕ) (rev : Bool) : ℂ := if rev then (-1:ℂ)^r else 1

theorem ordered_sign (r : ℕ) (rev : Bool) {j : ℕ} (hj : j < 2^r) :
    mark r (address r rev j) = firstSign r rev * mark r j := by
  cases rev with
  | false => simp [address,firstSign]
  | true => simpa [address,firstSign] using mirror_mark hj

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

def product (U V : Op W) (σ : ℕ → ℂ) : ℕ → Op (Stream W)
  | 0 => 1
  | m+1 => cell U V (σ m) * product U V σ m

theorem product_congr (U V : Op W) {σ τ : ℕ → ℂ} {n : ℕ}
    (h : ∀ i < n, σ i=τ i) : product U V σ n = product U V τ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [product,product,h n (Nat.lt_succ_self n),ih (fun i hi ↦ h i (by omega))]

theorem concatenate (U V : Op W) (σ : ℕ → ℂ) (n m : ℕ) :
    product U V σ (n+m) =
      product U V (fun i ↦ σ (n+i)) m * product U V σ n := by
  induction m with
  | zero => rw [Nat.add_zero,product,one_mul]
  | succ m ih =>
    rw [Nat.add_succ,product,product,ih,mul_assoc]

theorem product_fold (U V : Op W) (s : ℂ) (r : ℕ) :
    product U V (fun i ↦ s*mark r i) (2^r) = fold (cell U V) r s := by
  induction r generalizing s with
  | zero => simp [product,mark,fold]
  | succ r ih =>
    rw [twice_length,concatenate,fold]
    have h₀ : product U V (fun i ↦ s*mark (r+1) i) (2^r) =
        product U V (fun i ↦ s*mark r i) (2^r) :=
      product_congr U V (fun i hi ↦ by rw [lower_half hi])
    have h₁ : product U V (fun i ↦ s*mark (r+1) (2^r+i)) (2^r) =
        product U V (fun i ↦ (-s)*mark r i) (2^r) :=
      product_congr U V (fun i _ ↦ by rw [upper_half,mul_neg,neg_mul])
    rw [h₀,h₁,ih,ih]

theorem ordered_cancellation (U V : Op W) (r : ℕ) (rev : Bool) (q : W)
    {d : ℕ} (hd : d < 2*r+1) (ho : d%2=1) :
    product U V (fun i ↦ mark r (address r rev i)) (2^r) (initial q) d = 0 := by
  rw [product_congr U V (n := 2^r) (fun i hi ↦ ordered_sign r rev hi),product_fold]
  exact fold_cancellation U V _ _ _ hd ho

#print axioms twice_length
#print axioms lower_half
#print axioms upper_half
#print axioms marks_real
#print axioms mirror_mark
#print axioms ordered_sign
#print axioms product_congr
#print axioms concatenate
#print axioms product_fold
#print axioms ordered_cancellation

end Helmholtz.Instability.PatchChain
end
