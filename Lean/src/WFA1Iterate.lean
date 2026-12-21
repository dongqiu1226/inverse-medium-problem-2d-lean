import WFA1Amplitude

/-! Lemma 4.2. After n steps the derivative cost stays uniform in the
two-dimensional frame, the frequency in its bounded set and the space point.
The geometric cost is fixed before the small parameter. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.WFA1

def iterCost (N : ℕ) (D B L : ℝ) := 2^N * (D + B*(2*L+2))

variable {R A B D h L : ℝ} {f b d : Amp} {x u v ξ : Plane}

theorem iter_bound {N : ℕ} (hf : Budget N R A f x) (hd : Budget N R (D*(h*R)) d x)
    (hb : Budget N R B b x) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hξ : ‖ξ‖ ≤ L) (hh : 0 ≤ h) (hs : h*R ≤ 1) (hD : 0 ≤ D)
    (n : ℕ) (hn : 2*n ≤ N) :
    Budget (N - 2*n) R ((iterCost N D B L)^n * A * (h*R)^n)
      ((advance h u v ξ d b)^[n] f) x := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    let M := N - 2*(n+1)
    have hm : M + 2 = N - 2*n := by unfold M; omega
    have hm' : M ≤ N := Nat.sub_le _ _
    have hi := ih (by omega)
    rw [←hm] at hi
    have ht := hi.advance (hd.adjust hm' le_rfl) (hb.adjust hm' le_rfl) hu hv hξ hh hs
    rw [Function.iterate_succ_apply']
    apply ht.adjust le_rfl
    have hL := (norm_nonneg ξ).trans hξ
    have hB := hb.bound
    have hR := hf.cost
    have hc : iterCost M D B L ≤ iterCost N D B L :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm') (by positivity)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hi.bound)
      (by positivity : 0 ≤ h*R)).trans_eq ?_
    rw [pow_succ,pow_succ]
    ring

theorem iter_value (n : ℕ) (hf : Budget (2*n) R A f x)
    (hd : Budget (2*n) R (D*(h*R)) d x) (hb : Budget (2*n) R B b x)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hξ : ‖ξ‖ ≤ L) (hh : 0 ≤ h) (hs : h*R ≤ 1) (hD : 0 ≤ D) :
    ‖((advance h u v ξ d b)^[n] f) x‖ ≤ (iterCost (2*n) D B L)^n * A * (h*R)^n :=
  (iter_bound hf hd hb hu hv hξ hh hs hD n le_rfl).value

#print axioms iter_bound
#print axioms iter_value
end Helmholtz.WFA1
end
