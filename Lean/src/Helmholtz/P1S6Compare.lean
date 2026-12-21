import Helmholtz.P1S6Difference

/-! Section 6. Stability of a source-patch comparison from a quiet initial section. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ χ : ℝ → ℂ} {a b s : ℝ} {ι : Type*} {k B C D x y r : ι → ℝ} {d : ℕ}
    {u v : ι → ℝ × ℝ → ℂ}

theorem rapid_diff_leak (hk : ∀ i, 1 ≤ k i) (hψ : Test ψ)
    (hu : ∀ i, Patch (u i)) (hv : ∀ i, Patch (v i))
    (hl : Rapid k (fun i => leakage a b (k i) (traceX ψ (u i) (y i))))
    (hl' : Rapid k (fun i => leakage a b (k i) (traceX ψ (v i) (y i)))) :
    Rapid k (fun i => leakage a b (k i) (traceX ψ (diff (u i) (v i)) (y i))) :=
  (hl.add hl').mono hk (fun _ => leakage_nonneg _ _ _ _)
    (fun i => (hu i).diff_leak (hv i) hψ _ _ _ _)

theorem compare_right
    (h : Cone χ a b s) (hk : ∀ i, 1 ≤ k i) (hs : ∀ i, 1 ≤ s*k i)
    (ha : ∀ i, 2 ≤ a*k i) (hx : ∀ i, ψ (x i) = 1)
    (hy : ∀ i, χ (y i) = 1) (hseg : ∀ i, r i ∈ Icc (0:ℝ) π)
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hu : ∀ i, Patch (u i)) (hv : ∀ i, Patch (v i))
    (hi : ∀ i, OnSection ψ χ (u i) (B i)) (hi' : ∀ i, OnSection ψ χ (v i) (B i))
    (hr : ∀ i, ∀ z ∈ tsupport ψ, ∀ t ∈ Icc (0:ℝ) π, ∀ p ∈ tsupport χ,
      helm (angular (k i)) (u i) (z+t,p) = helm (angular (k i)) (v i) (z+t,p))
    (hw : ∀ i, OnStrip ψ χ (u i) (C i)) (hw' : ∀ i, OnStrip ψ χ (v i) (C i))
    (ht : ∀ i, OnStrip ψ χ (dy (u i)) (D i)) (ht' : ∀ i, OnStrip ψ χ (dy (v i)) (D i))
    (hl : Rapid k (fun i => leakage a b (k i) (traceX ψ (travel (r i) (u i)) (y i))))
    (hl' : Rapid k (fun i => leakage a b (k i) (traceX ψ (travel (r i) (v i)) (y i)))) :
    Agrees k (fun i => u i (x i+r i,y i)) (fun i => v i (x i+r i,y i)) := by
  have hh : ∀ i, OnStrip ψ χ (helm (angular (k i)) (diff (u i) (v i))) (B i+B i) := by
    intro i z hz t ht p hq
    rw [(hu i).diff_helm (hv i),diff,hr i z hz t ht p hq,sub_self,norm_zero]
    exact add_nonneg (hp.bounded.nonneg i) (hp.bounded.nonneg i)
  have he := rapid_diff_leak hk hψ (fun i => (hu i).travel_patch (r i))
    (fun i => (hv i).travel_patch (r i)) hl hl'
  have he' : Rapid k (fun i => leakage a b (k i)
      (traceX ψ (travel (r i) (diff (u i) (v i))) (y i))) := he
  exact positive_advance h hk hs ha hx hy hseg (fun i => (hi i).diff_le (hi' i))
    (hp.add hp) (hc.add hc) (hd.add hd) hψ hχ (fun i => (hu i).diff_patch (hv i))
    hh (fun i => (hw i).diff_le (hw' i)) (fun i => by
      rw [(hu i).diff_dy (hv i)]
      exact (ht i).diff_le (ht' i)) he'

theorem compare_left
    (h : Cone χ a b s) (hk : ∀ i, 1 ≤ k i) (hs : ∀ i, 1 ≤ s*k i)
    (ha : ∀ i, 2 ≤ a*k i) (hx : ∀ i, ψ (x i) = 1)
    (hy : ∀ i, χ (y i) = 1) (hseg : ∀ i, r i ∈ Icc (0:ℝ) π)
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hu : ∀ i, Patch (u i)) (hv : ∀ i, Patch (v i))
    (hi : ∀ i, OnSection ψ χ (u i) (B i)) (hi' : ∀ i, OnSection ψ χ (v i) (B i))
    (hr : ∀ i, ∀ z ∈ tsupport ψ, ∀ t ∈ Icc (0:ℝ) π, ∀ p ∈ tsupport χ,
      helm (angular (k i)) (u i) (z-t,p) = helm (angular (k i)) (v i) (z-t,p))
    (hw : ∀ i, BackStrip ψ χ (u i) (C i)) (hw' : ∀ i, BackStrip ψ χ (v i) (C i))
    (ht : ∀ i, BackStrip ψ χ (dy (u i)) (D i)) (ht' : ∀ i, BackStrip ψ χ (dy (v i)) (D i))
    (hl : Rapid k (fun i => leakage (-b) (-a) (k i) (traceX ψ (travel (-(r i)) (u i)) (y i))))
    (hl' : Rapid k (fun i => leakage (-b) (-a) (k i) (traceX ψ (travel (-(r i)) (v i)) (y i)))) :
    Agrees k (fun i => u i (x i-r i,y i)) (fun i => v i (x i-r i,y i)) := by
  have hh : ∀ i, BackStrip ψ χ (helm (angular (k i)) (diff (u i) (v i))) (B i+B i) := by
    intro i z hz t ht p hq
    rw [(hu i).diff_helm (hv i),diff,hr i z hz t ht p hq,sub_self,norm_zero]
    exact add_nonneg (hp.bounded.nonneg i) (hp.bounded.nonneg i)
  have he := rapid_diff_leak hk hψ (fun i => (hu i).travel_patch (-(r i)))
    (fun i => (hv i).travel_patch (-(r i))) hl hl'
  have he' : Rapid k (fun i => leakage (-b) (-a) (k i)
      (traceX ψ (travel (-(r i)) (diff (u i) (v i))) (y i))) := he
  exact negative_advance h hk hs ha hx hy hseg (fun i => (hi i).diff_le (hi' i))
    (hp.add hp) (hc.add hc) (hd.add hd) hψ hχ (fun i => (hu i).diff_patch (hv i))
    hh (fun i => (hw i).diff_le (hw' i)) (fun i => by
      rw [(hu i).diff_dy (hv i)]
      exact (ht i).diff_le (ht' i)) he'

#print axioms rapid_diff_leak
#print axioms compare_right
#print axioms compare_left
end Helmholtz.Instability.P1Strip
