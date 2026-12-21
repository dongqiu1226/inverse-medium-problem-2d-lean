import Helmholtz.P1S6Negative
import Helmholtz.P1S6AdvancePoint

/-! Section 6. Microlocal forward uniqueness on every intermediate section. -/
noncomputable section
open scoped ContDiff Real FourierTransform
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ χ : ℝ → ℂ} {a b s : ℝ}

theorem positive_advance_row {ι : Type*} {k B C D ξ r y : ι → ℝ} {d : ℕ}
    {w : ι → ℝ × ℝ → ℂ}
    (h : Cone χ a b s) (hk : ∀ i, 1 ≤ k i) (hs : ∀ i, 1 ≤ s*k i)
    (ha : ∀ i, 2 ≤ a*k i) (hξ : ∀ i, ξ i ∈ Icc (a*k i) (b*k i))
    (hy : ∀ i, χ (y i) = 1) (hseg : ∀ i, r i ∈ Icc (0:ℝ) π)
    (hinit : ∀ i, OnSection ψ χ (w i) (B i))
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hw : ∀ i, Patch (w i))
    (hr : ∀ i, OnStrip ψ χ (helm (angular (k i)) (w i)) (B i))
    (hw' : ∀ i, OnStrip ψ χ (w i) (C i))
    (ht : ∀ i, OnStrip ψ χ (dy (w i)) (D i)) :
    Rapid k (fun i => ‖row (ξ i) ψ (travel (r i) (w i)) (y i)‖) := by
  have hx (i) : k i ≤ s*k i^2 := by
    rw [sq,← mul_assoc]
    exact le_mul_of_one_le_left (by linarith [hk i]) (hs i)
  have hX : Growth k 2 (fun i => s*k i^2) := ((Growth.self hk).pow 2).scale h.spos.le
  have hu (i) := h.gap (hk i) (hξ i)
  have hg : Growth k 1 ξ :=
    ((Growth.self hk).scale (h.apos.le.trans h.ab)).mono
      (fun i => (show (0:ℝ) ≤ 2 by norm_num).trans ((ha i).trans (hξ i).1))
      (fun i => (hξ i).2)
  have hh := advance_point_rapid (y:=y) (ξ:=ξ) hk hx hX (div_nonneg (sq_nonneg b) h.spos.le)
    (fun i => (hu i).1) (fun i => (hu i).2.1) (angular_growth hk)
    (fun i => (ha i).trans (hξ i).1) (fun i => (hu i).2.2) hg hseg hinit
    hp hc hd hψ hχ hw hr hw' ht
  simp only [travel_mask,row_mask,hy,one_mul] at hh
  exact hh

theorem positive_advance {ι : Type*} {k B C D x y r : ι → ℝ} {d : ℕ}
    {v : ι → ℝ × ℝ → ℂ} {a b s : ℝ}
    (h : Cone χ a b s) (hk : ∀ i, 1 ≤ k i) (hs : ∀ i, 1 ≤ s*k i)
    (ha : ∀ i, 2 ≤ a*k i) (hx : ∀ i, ψ (x i) = 1)
    (hy : ∀ i, χ (y i) = 1) (hseg : ∀ i, r i ∈ Icc (0:ℝ) π)
    (hinit : ∀ i, OnSection ψ χ (v i) (B i))
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hw : ∀ i, Patch (v i))
    (hr : ∀ i, OnStrip ψ χ (helm (angular (k i)) (v i)) (B i))
    (hw' : ∀ i, OnStrip ψ χ (v i) (C i))
    (ht : ∀ i, OnStrip ψ χ (dy (v i)) (D i))
    (h₁ : Rapid k (fun i => leakage a b (k i) (traceX ψ (travel (r i) (v i)) (y i)))) :
    Rapid k (fun i => ‖v i (x i+r i,y i)‖) := by
  let p : Samples k a b → ι := fun z => z.1.1
  have hg := positive_advance_row (w:=fun z => v (p z)) (ξ:=fun z => 2*π*z.1.2)
    (y:=fun z => y (p z)) (r:=fun z => r (p z)) h (fun z => hk _) (fun z => hs _)
    (fun z => ha _) sample_in_cone (fun z => hy _) (fun z => hseg _) (fun z => hinit _)
    (hp.reindex p) (hc.reindex p) (hd.reindex p) hψ hχ (fun z => hw _)
    (fun z => hr _) (fun z => hw' _) (fun z => ht _)
  have hv := invert_rapid x hk h.ab (fun i => ((hw i).travel_patch _).trace_test hψ (y i)) h₁
    (by simp_rw [trace_transform]; exact hg)
  simpa only [traceX,hx,one_mul,travel] using hv

#print axioms positive_advance_row
#print axioms positive_advance
end Helmholtz.Instability.P1Strip
