import Helmholtz.P1S6Growth

/-! Section 6. All powers of the physical frequency in the local strip estimate. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ι : Type*} {k X q B C D u : ι → ℝ} {d : ℕ} {A : ℝ}

theorem Rapid.from_iterations (hk : ∀ i, 1 ≤ k i) (hx : ∀ i, k i ≤ X i)
    (hu : ∀ i, 0 ≤ u i) (hb : ∀ n : ℕ, Growth k d (fun i => X i^n * u i)) :
    Rapid k u := by
  intro n
  obtain ⟨L,hL,h⟩ := (hb (n+d)).bound
  refine ⟨fun i => mul_nonneg (pow_nonneg (by linarith [hk i]) _) (hu i),L,hL,fun i => ?_⟩
  rw [pow_zero,mul_one]
  have hi : 0 < k i := by linarith [hk i]
  apply le_of_mul_le_mul_right _ (pow_pos hi d)
  rw [mul_right_comm,← pow_add]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi.le (hx i) _) (hu i)).trans (h i)

theorem stripError_growth (N : ℕ) (hk : ∀ i, 1 ≤ k i) (hX : Growth k 2 X)
    (hA : 0 ≤ A) (hq : Growth k 1 q) (hp : Rapid k B)
    (hc : Growth k d C) (hd : Growth k d D) :
    Growth k (1+(2+d*2)) (fun i => stripError N A (X i) (q i) (B i) (C i) (D i)) := by
  let e := 2+d*2
  have hs : Growth k e (fun i => X i^N * B i^2) := by
    have ht := (hp.pow_two.mul (hX.pow N)).bounded
    simp_rw [mul_comm (B _ ^2)] at ht
    exact ht.raise hk (Nat.zero_le e)
  have hm : Growth k e (fun i => (X i+2)*C i^2 + 2*D i^2) :=
    ((hX.add ((Growth.constant k (show (0:ℝ) ≤ 2 by norm_num)).raise hk
      (by decide : 0 ≤ (2:ℕ)))).mul (hc.pow 2)).add
      (((hd.pow 2).scale (show (0:ℝ) ≤ 2 by norm_num)).raise hk (by omega))
  have hq' : Growth k 1 (fun i => 64+2*Real.pi^2*q i) :=
    ((Growth.constant k (by norm_num : (0:ℝ) ≤ 64)).raise hk (by decide : 0 ≤ (1:ℕ))).add
      (hq.scale (by positivity))
  have ht := hq'.mul
    ((hs.scale (show (0:ℝ) ≤ 4 by norm_num)).add
      (((hs.add hm).scale (show (0:ℝ) ≤ (90+16*A)^N by positivity)).scale
        (show (0:ℝ) ≤ 18 by norm_num)))
  exact (ht.add ((hm.scale (show (0:ℝ) ≤ 4 by norm_num)).raise hk
    (by omega))).scale (by positivity)

theorem strip_mass_rapid {ψ χ : ℝ → ℂ} {w : ι → ℝ × ℝ → ℂ} {ξ : ι → ℝ}
    (hk : ∀ i, 1 ≤ k i) (hx : ∀ i, k i ≤ X i) (hX : Growth k 2 X)
    (hA : 0 ≤ A) (hx' : ∀ i, X i ≤ ξ i^2) (hy : ∀ i, ξ i^2 ≤ A*X i)
    (hq : Growth k 1 q) (hξ : ∀ i, 2 ≤ ξ i)
    (he : ∀ i, Elliptic (q i) (ξ i) (X i) (tsupport (deriv χ)))
    (hp : Rapid k B) (hc : Growth k d C) (hd : Growth k d D)
    (hψ : Test ψ) (hχ : Test χ) (hw : ∀ i, Patch (w i))
    (hr : ∀ i, OnStrip ψ χ (helm (q i) (w i)) (B i))
    (hs : ∀ i, OnStrip ψ χ (w i) (C i))
    (ht : ∀ i, OnStrip ψ χ (dy (w i)) (D i)) :
    Rapid k (fun i => mass (row (ξ i) ψ (delta (q i) (mask χ (w i))))) := by
  apply Rapid.from_iterations (d:=1+(2+d*2)) hk hx (fun _ => mass_nonneg _)
  intro n
  have hu := (stripError_growth n hk hX hA hq hp hc hd).scale (cost_nonneg ψ χ (4*n+2))
  exact hu.mono (fun i => mul_nonneg (pow_nonneg (hX.nonneg i) _) (mass_nonneg _))
    (fun i => (hw i).strip_half_turn n hψ hχ ((hk i).trans (hx i)) hA (hx' i)
      (hy i) (hq.nonneg i) (hξ i) (he i) (hr i) (hs i) (ht i))

#print axioms Rapid.from_iterations
#print axioms stripError_growth
#print axioms strip_mass_rapid
end Helmholtz.Instability.P1Strip
