import Mathlib

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Commutation of mixed real derivatives of a two-variable generator.
The finite-order statement is local at the point of the chord and
uses only symmetry of the second derivative.
-/
noncomputable section
namespace Helmholtz.P1S5Partial
open Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1350000

abbrev Map := ℝ × ℝ → ℂ
def D (v : ℝ × ℝ) (F : Map) (z : ℝ × ℝ) := fderiv ℝ F z v
def Y : ℝ × ℝ := (0,1)
def T : ℝ × ℝ := (1,0)
def vertical (F : Map) : ℕ → Map
  | 0 => F
  | k+1 => D Y (vertical F k)

variable {F : Map} {v w z : ℝ × ℝ} {k n : ℕ}

theorem regular (hf : ContDiffAt ℝ (n+1 : ℕ) F z) (v : ℝ × ℝ) :
    ContDiffAt ℝ n (D v F) z :=
  (hf.fderiv_right (by simp : (n:ℕ∞ω)+1 ≤ ↑(n+1 : ℕ))).clm_apply contDiffAt_const

theorem smooth (hf : ContDiffAt ℝ (n+k : ℕ) F z) :
    ContDiffAt ℝ n (vertical F k) z := by
  induction k generalizing n with
  | zero => exact hf
  | succ k ih =>
    rw [vertical]
    apply regular
    apply ih
    rwa [show n+1+k=n+(k+1) by omega]

theorem second (hf : ContDiffAt ℝ 2 F z) (v w : ℝ × ℝ) :
    D v (D w F) z = fderiv ℝ (fderiv ℝ F) z v w := by
  have hd := (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

theorem commute (hf : ContDiffAt ℝ (k+1 : ℕ) F z) (v : ℝ × ℝ) :
    vertical (D v F) k z = D v (vertical F k) z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have he : vertical (D v F) k =ᶠ[𝓝 z] D v (vertical F k) := by
      filter_upwards [hf.eventually (by simp)] with p hp
      exact ih (hp.of_le (by exact_mod_cast (show k+1 ≤ k+1+1 by omega)))
    have hc : ContDiffAt ℝ 2 (vertical F k) z := by
      have hh : ContDiffAt ℝ (2+k : ℕ) F z := by
        rwa [show 2+k=k+1+1 by omega]
      simpa using smooth (n:=2) (k:=k) hh
    change D Y (vertical (D v F) k) z = D v (D Y (vertical F k)) z
    have he' : D Y (vertical (D v F) k) z = D Y (D v (vertical F k)) z :=
      congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℂ => f Y) (he.fderiv_eq (𝕜:=ℝ))
    rw [he',second hc,second hc]
    exact hc.isSymmSndFDerivAt (by simp) Y v

theorem merge (F : Map) (n k : ℕ) :
    vertical (vertical F k) n = vertical F (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vertical,ih,← Nat.add_assoc]; rfl

theorem column (hf : ContDiffAt ℝ k F z) :
    iteratedDeriv k (fun p => F (z.1,p)) z.2 = vertical F k z := by
  induction k generalizing z with
  | zero => simp [vertical]
  | succ k ih =>
    have he : iteratedDeriv k (fun p => F (z.1,p)) =ᶠ[𝓝 z.2]
        (fun p => vertical F k (z.1,p)) := by
      have ht : ContinuousAt (fun p => (z.1,p)) z.2 := by fun_prop
      filter_upwards [ht.eventually (hf.eventually (by simp))] with p hp
      exact ih (z:=(z.1,p)) (hp.of_le (by exact_mod_cast Nat.le_succ k))
    have hd := (smooth (k:=k) (n:=1)
      (F:=F) (z:=z) (by rwa [Nat.add_comm])).differentiableAt (by simp)
    have ht : HasDerivAt (fun p => (z.1,p)) Y z.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    rw [iteratedDeriv_succ,he.deriv_eq,vertical]
    exact (hd.hasFDerivAt.comp_hasDerivAt _ ht).deriv

#print axioms regular
#print axioms smooth
#print axioms second
#print axioms commute
#print axioms merge
#print axioms column
end Helmholtz.P1S5Partial
end
