import Helmholtz.P1TaylorFlow

/-!
Class C, source/main.tex 3183–3198.
The envelope theorem for pairs of complex phase jets at a moving
stationary angle. Only equality of the generator at equal momenta is
needed. The path may be polynomial in the auxiliary time s.
-/
noncomputable section
namespace Helmholtz.P1Flow
open Polynomial Helmholtz.Concentration
set_option maxHeartbeats 1000000

def table (Φ : PhaseJet) (z z' : Plane) (θ : ℝ) (i k : ℕ) :=
  iteratedDeriv k (fun u : ℝ => Φ i z' u - Φ i z u) θ

theorem substituted_eq {N J j : ℕ} (hj : j ≤ J) (hN : j ≤ N)
    (Φ : PhaseJet) (z z' : Plane) (θ : ℝ) (a : ℕ → ℂ) (d : ℕ) :
    (compose N (taylor J (fun i n => table Φ z z' θ i (n+d))) (correction J a)).coeff j =
      substituted Φ J z z' θ a d j := by
  rw [compose_coeff hN,substituted]
  apply Finset.sum_congr rfl
  intro i hi
  replace hi := Finset.mem_range.mp hi
  apply Finset.sum_congr rfl
  intro n _
  rw [taylor_coeff (by omega : i ≤ J),table]
  ring

theorem stationarity_product {J j : ℕ} (hj : j ≤ J) (Φ : PhaseJet)
    (z z' : Plane) (θ : ℝ) (a : ℕ → ℂ) (b : ℂ[X])
    (hs : ∀ i ≤ J, substituted Φ J z z' θ a 1 i = 0) :
    (compose J (shift (taylor J (table Φ z z' θ))) (correction J a) * b).coeff j = 0 := by
  rw [taylor_shift,coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,k⟩ hik
  have h : i+k = j := by simpa using hik
  have hi : i ≤ J := by omega
  rw [substituted_eq hi hi Φ z z' θ a 1,hs i hi,zero_mul]

/-- At a single time s, take the derivative of the angular Taylor table
at fixed angle. The derivative of the moving correction cancels. -/
theorem envelope {J j : ℕ} (hj : j ≤ J)
    {Φ : ℝ → PhaseJet} {z z' : Plane} {θ s : ℝ}
    {a : ℝ → ℕ → ℂ} {b : ℕ → ℂ} {V : ℕ → ℂ[X]}
    (ha : ∀ i, 1 ≤ i → i ≤ J → HasDerivAt (fun t => a t i) (b i) s)
    (hu : ∀ n ≤ J+1, JetDeriv (fun t => taylor J (table (Φ t) z z' θ) n) (V n) s)
    (hs : ∀ i ≤ J, substituted (Φ s) J z z' θ (a s) 1 i = 0) :
    HasDerivAt (fun t => substituted (Φ t) J z z' θ (a t) 0 j)
      ((compose (J+1) V (correction J (a s))).coeff j) s := by
  have h := JetDeriv.compose_rule (U := fun t => taylor J (table (Φ t) z z' θ))
    (JetDeriv.correction ha) hu j
  rw [coeff_add,stationarity_product hj _ _ _ _ _ _ hs,add_zero] at h
  have hfun : (fun t => (compose (J+1) (taylor J (table (Φ t) z z' θ))
      (correction J (a t))).coeff j) =
      fun t => substituted (Φ t) J z z' θ (a t) 0 j := by
    funext t
    exact substituted_eq hj (by omega) _ _ _ _ _ 0
  rw [hfun] at h
  exact h

/-- At the left endpoint the momentum is P. At the right endpoint it
is P plus the angular derivative of the difference. G is the coefficient
map of the same generator at the common moving angle, including λ. -/
theorem critical_constant {J : ℕ}
    {Φ : ℝ → PhaseJet} {z z' : Plane} {θ : ℝ}
    {a : ℝ → ℕ → ℂ} {b : ℝ → ℕ → ℂ} {V : ℝ → ℕ → ℂ[X]}
    (P : ℝ → Fin (J+1) → ℂ) (G : ℝ → (Fin (J+1) → ℂ) → ℕ → ℂ)
    (ha : ∀ s, ∀ i, 1 ≤ i → i ≤ J → HasDerivAt (fun t => a t i) (b s i) s)
    (hu : ∀ s, ∀ n ≤ J+1, JetDeriv (fun t => taylor J (table (Φ t) z z' θ) n) (V s n) s)
    (hs : ∀ s, ∀ i ≤ J, substituted (Φ s) J z z' θ (a s) 1 i = 0)
    (hgen : ∀ s, ∀ j ≤ J, (compose (J+1) (V s) (correction J (a s))).coeff j =
      G s (fun i => P s i + substituted (Φ s) J z z' θ (a s) 1 i.val) j - G s (P s) j) :
    ∀ j ≤ J, substituted (Φ 1) J z z' θ (a 1) 0 j =
      substituted (Φ 0) J z z' θ (a 0) 0 j := by
  intro j hj
  have hd (s : ℝ) : HasDerivAt (fun t => substituted (Φ t) J z z' θ (a t) 0 j) 0 s := by
    have h := envelope hj (ha s) (hu s) (hs s)
    have he : (fun i : Fin (J+1) => P s i +
        substituted (Φ s) J z z' θ (a s) 1 i.val) = P s := by
      funext i
      rw [hs s i.val (Nat.le_of_lt_succ i.isLt),add_zero]
    rw [hgen s j hj,he,sub_self] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 1 0

#print axioms substituted_eq
#print axioms stationarity_product
#print axioms envelope
#print axioms critical_constant
end Helmholtz.P1Flow
end
