import Helmholtz.P1S6Reflect

/-! Section 6. The reverse phase for the opposite horizontal cone. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ χ : ℝ → ℂ}

theorem negative_half {ι : Type*} {k B C D x y : ι → ℝ} {d : ℕ}
    {v : ι → ℝ × ℝ → ℂ} {a b s : ℝ}
    (h : Cone χ a b s) (hk : ∀ i, 1 ≤ k i) (hs : ∀ i, 1 ≤ s*k i)
    (ha : ∀ i, 2 ≤ a*k i) (hx : ∀ i, ψ (x i) = 1)
    (hy : ∀ i, χ (y i) = 1) (hy' : ∀ i, χ (-(y i)) = 1)
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hw : ∀ i, Patch (v i))
    (hr : ∀ i, BackStrip ψ χ (helm (angular (k i)) (v i)) (B i))
    (hw' : ∀ i, BackStrip ψ χ (v i) (C i))
    (ht : ∀ i, BackStrip ψ χ (dy (v i)) (D i))
    (h₀ : Rapid k (fun i => leakage (-b) (-a) (k i) (traceX ψ (v i) (y i))))
    (h₁ : Rapid k (fun i => leakage (-b) (-a) (k i) (traceX ψ (travel (-π) (v i)) (-(y i))))) :
    Rapid k (fun i => ‖v i (x i-π,-y i) - phase (angular (k i))*v i (x i,y i)‖) := by
  have hr' (i) : OnStrip (reflect ψ) χ (helm (angular (k i)) (flipX (v i))) (B i) := by
    rw [(hw i).flipX_helm]
    exact (hr i).reflect_eq
  have ht' (i) : OnStrip (reflect ψ) χ (dy (flipX (v i))) (D i) := by
    rw [(hw i).flipX_dy]
    exact (ht i).reflect_eq
  have h₀' : Rapid k (fun i => leakage a b (k i)
      (traceX (reflect ψ) (flipX (v i)) (y i))) := by
    change Rapid k (fun i => leakage a b (k i) (reflect (traceX ψ (v i) (y i))))
    simp_rw [leakage_reflect]
    exact h₀
  have h₁' : Rapid k (fun i => leakage a b (k i)
      (traceX (reflect ψ) (travel π (flipX (v i))) (-(y i)))) := by
    have he (i) : traceX (reflect ψ) (travel π (flipX (v i))) (-(y i)) =
        reflect (traceX ψ (travel (-π) (v i)) (-(y i))) := by
      funext z
      simp [reflect,traceX,travel,flipX,add_comm]
    simp_rw [he,leakage_reflect]
    exact h₁
  have hh := positive_half (ψ:=reflect ψ) (x:=fun i => -(x i)) (y:=y)
    (v:=fun i => flipX (v i)) h hk hs ha (fun i => by simp [reflect,hx i])
    hy hy' hp hc hd hψ.reflected hχ (fun i => (hw i).flipX_patch)
    hr' (fun i => (hw' i).reflect_eq) ht' h₀' h₁'
  simpa only [flipX,neg_add,neg_neg,sub_eq_add_neg] using hh

#print axioms negative_half
end Helmholtz.Instability.P1Strip
