import Helmholtz.P1S6Motion

/-! Section 6. Microlocal uniqueness to the left of a section. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ χ : ℝ → ℂ}

theorem negative_advance {ι : Type*} {k B C D x y r : ι → ℝ} {d : ℕ}
    {v : ι → ℝ × ℝ → ℂ} {a b s : ℝ}
    (h : Cone χ a b s) (hk : ∀ i, 1 ≤ k i) (hs : ∀ i, 1 ≤ s*k i)
    (ha : ∀ i, 2 ≤ a*k i) (hx : ∀ i, ψ (x i) = 1)
    (hy : ∀ i, χ (y i) = 1) (hseg : ∀ i, r i ∈ Icc (0:ℝ) π)
    (hinit : ∀ i, OnSection ψ χ (v i) (B i))
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hw : ∀ i, Patch (v i))
    (hr : ∀ i, BackStrip ψ χ (helm (angular (k i)) (v i)) (B i))
    (hw' : ∀ i, BackStrip ψ χ (v i) (C i))
    (ht : ∀ i, BackStrip ψ χ (dy (v i)) (D i))
    (h₁ : Rapid k (fun i => leakage (-b) (-a) (k i)
        (traceX ψ (travel (-(r i)) (v i)) (y i)))) :
    Rapid k (fun i => ‖v i (x i-r i,y i)‖) := by
  have h₀ (i) : OnSection (reflect ψ) χ (flipX (v i)) (B i) :=
    fun x h y ht => hinit i _ (reflect_support ψ h) y ht
  have hr' (i) : OnStrip (reflect ψ) χ (helm (angular (k i)) (flipX (v i))) (B i) := by
    rw [(hw i).flipX_helm]
    exact (hr i).reflect_eq
  have ht' (i) : OnStrip (reflect ψ) χ (dy (flipX (v i))) (D i) := by
    rw [(hw i).flipX_dy]
    exact (ht i).reflect_eq
  have h₁' : Rapid k (fun i => leakage a b (k i)
      (traceX (reflect ψ) (travel (r i) (flipX (v i))) (y i))) := by
    have he (i) : traceX (reflect ψ) (travel (r i) (flipX (v i))) (y i) =
        reflect (traceX ψ (travel (-(r i)) (v i)) (y i)) := by
      funext z
      simp [reflect,traceX,travel,flipX,add_comm]
    simp_rw [he,leakage_reflect]
    exact h₁
  have hh := positive_advance (ψ:=reflect ψ) (x:=fun i => -(x i)) (y:=y)
    (v:=fun i => flipX (v i)) h hk hs ha (fun i => by simp [reflect,hx i])
    hy hseg h₀ hp hc hd hψ.reflected hχ (fun i => (hw i).flipX_patch)
    hr' (fun i => (hw' i).reflect_eq) ht' h₁'
  simpa only [flipX,neg_add,neg_neg,sub_eq_add_neg] using hh


#print axioms negative_advance
end Helmholtz.Instability.P1Strip
