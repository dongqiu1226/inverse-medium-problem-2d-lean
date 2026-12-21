import Helmholtz.P1S6StripPDE
import Helmholtz.P1S6Point

/-! Section 6. The physical positive cone in dimensionless coordinates, with
κ = k/λ. Every constant is uniform along an arbitrary family of fields. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def angular (κ : ℝ) := order κ 1

theorem angular_identity (κ : ℝ) : angular κ * (angular κ+1) = κ^2 := by
  simpa [angular] using order_identity κ 1 one_ne_zero

theorem angular_nonneg (κ : ℝ) : 0 ≤ angular κ := by
  have hp := Real.sqrt_nonneg ((κ/1)^2+1/4)
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ (κ/1)^2+1/4 by positivity)
  unfold angular order
  nlinarith [sq_nonneg (κ/1)]

theorem angular_growth {ι : Type*} {k : ι → ℝ} (hk : ∀ i, 1 ≤ k i) :
    Growth k 1 (fun i => angular (k i)) :=
  (Growth.self hk).mono (fun _ => angular_nonneg _) (fun i => by
    nlinarith [angular_identity (k i),angular_nonneg (k i),hk i])

structure Cone (χ : ℝ → ℂ) (a b s : ℝ) : Prop where
  apos : 0 < a
  ab : a ≤ b
  spos : 0 < s
  sa : s ≤ a^2
  edge : ∀ y ∈ tsupport (deriv χ), index y + s ≤ a^2

variable {χ ψ : ℝ → ℂ} {a b s : ℝ}

theorem Cone.gap (h : Cone χ a b s) {κ ξ : ℝ} (hk : 1 ≤ κ)
    (hξ : ξ ∈ Icc (a*κ) (b*κ)) :
    s*κ^2 ≤ ξ^2 ∧ ξ^2 ≤ b^2/s * (s*κ^2) ∧
      Elliptic (angular κ) ξ (s*κ^2) (tsupport (deriv χ)) := by
  have ht : 0 ≤ a*κ := mul_nonneg h.apos.le (by linarith)
  have hu := pow_le_pow_left₀ ht hξ.1 2
  have hv := pow_le_pow_left₀ (ht.trans hξ.1) hξ.2 2
  rw [mul_pow] at hu hv
  refine ⟨(mul_le_mul_of_nonneg_right h.sa (sq_nonneg _)).trans hu,?_,?_⟩
  · rw [← mul_assoc,div_mul_cancel₀ _ h.spos.ne']
    exact hv
  · intro y hy
    rw [angular_identity]
    linarith [mul_le_mul_of_nonneg_right (h.edge y hy) (sq_nonneg κ)]

theorem row_drop_mask (w : ℝ × ℝ → ℂ) (q ξ y : ℝ)
    (hy : χ y = 1) (hy' : χ (-y) = 1) :
    row ξ ψ (delta q (mask χ w)) y = row ξ ψ (delta q w) y := by
  simp [row,delta,flipY,travel,mask,hy,hy']

theorem positive_strip {ι : Type*} {k B C D ξ y : ι → ℝ} {d : ℕ}
    {w : ι → ℝ × ℝ → ℂ}
    (h : Cone χ a b s) (hk : ∀ i, 1 ≤ k i) (hs : ∀ i, 1 ≤ s*k i)
    (ha : ∀ i, 2 ≤ a*k i) (hξ : ∀ i, ξ i ∈ Icc (a*k i) (b*k i))
    (hy : ∀ i, χ (y i) = 1) (hy' : ∀ i, χ (-(y i)) = 1)
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hw : ∀ i, Patch (w i))
    (hr : ∀ i, OnStrip ψ χ (helm (angular (k i)) (w i)) (B i))
    (hw' : ∀ i, OnStrip ψ χ (w i) (C i))
    (ht : ∀ i, OnStrip ψ χ (dy (w i)) (D i)) :
    Rapid k (fun i => ‖row (ξ i) ψ (delta (angular (k i)) (w i)) (y i)‖) := by
  have hx (i) : k i ≤ s*k i^2 := by
    rw [sq,← mul_assoc]
    exact le_mul_of_one_le_left (by linarith [hk i]) (hs i)
  have hX : Growth k 2 (fun i => s*k i^2) := ((Growth.self hk).pow 2).scale h.spos.le
  have hu (i) := h.gap (hk i) (hξ i)
  have hh := strip_point_rapid (y:=y) (ξ:=ξ) hk hx hX (div_nonneg (sq_nonneg b) h.spos.le)
    (fun i => (hu i).1) (fun i => (hu i).2.1) (angular_growth hk)
    (fun i => (ha i).trans (hξ i).1) (fun i => (hu i).2.2)
    hp hc hd hψ hχ hw hr hw' ht
  have he (i) := row_drop_mask (ψ:=ψ) (w i) (angular (k i)) (ξ i) (y i) (hy i) (hy' i)
  simp_rw [he] at hh
  exact hh

#print axioms angular_identity
#print axioms angular_nonneg
#print axioms angular_growth
#print axioms Cone.gap
#print axioms row_drop_mask
#print axioms positive_strip
end Helmholtz.Instability.P1Strip
