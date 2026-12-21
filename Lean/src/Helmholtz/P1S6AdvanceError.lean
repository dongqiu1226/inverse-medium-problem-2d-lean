import Helmholtz.P1S6Rapid
import Helmholtz.P1S6LocalAdvance

/-! Section 6. Quantitative and rapid versions of propagation through a general fraction of the strip. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {C D X : ℝ}

def advanceError (N : ℕ) (A X q ξ B C D : ℝ) :=
  let M := (X+2)*C^2 + 2*D^2
  75^N * ((64+2*(π+ξ+q+1)^2*q) * (4*(X^N * B^2) + 18*((90+16*A)^N * (X^N * B^2 + M))) + M)

theorem factor_error (a b c d e r s : ℝ) :
    a * (b * (4*(c * (r*s)) + 18*(d*(c*(r*s)+r*e))) + r*e) =
      r * (a * (b *(4*(c*s) + 18*(d*(c*s+e))) + e)) := by ring

theorem Patch.section_zero {B ξ : ℝ} (N : ℕ) (hw : Patch w)
    (hψ : Test ψ) (hχ : Test χ) (hi : OnSection ψ χ w B) (j : ℕ) (hj : j ≤ 2*N) :
    mass (row ξ (jet ψ j) (mask χ w)) ≤ cost ψ χ (4*N+2)*B^2 := by
  have hh := hw.section_mass hψ hχ ξ hi (by omega : j ≤ 4*N+2)
    (by omega : 0 ≤ 4*N+2+1)
  simp only [jet] at hh
  exact hh

theorem Patch.strip_advance {A q ξ B r : ℝ} (N : ℕ) (hw : Patch w)
    (hψ : Test ψ) (hχ : Test χ) (hX : 1 ≤ X) (hA : 0 ≤ A) (hx : X ≤ ξ^2) (hy : ξ^2 ≤ A*X)
    (hq : 0 ≤ q) (hξ : 2 ≤ ξ) (he : Elliptic q ξ X (tsupport (deriv χ)))
    (hr : r ∈ Icc (0:ℝ) π) (hi : OnSection ψ χ w B)
    (hp : OnStrip ψ χ (helm q w) B) (hs : OnStrip ψ χ w C) (hd : OnStrip ψ χ (dy w) D) :
    X^N * mass (row ξ ψ (travel r (mask χ w))) ≤
      cost ψ χ (4*N+2) * advanceError N A X q ξ B C D := by
  have hX' : 0 ≤ X := by linarith
  have hcost := cost_nonneg ψ χ (4*N+2)
  have hb : 0 ≤ cost ψ χ (4*N+2) * B^2 := by positivity
  have hm : 0 ≤ cost ψ χ (4*N+2) * ((X+2)*C^2 + 2*D^2) := by positivity
  have hh := hw.local_advance N hψ hχ hX hA hx hy hq hξ he hb hm hr
    (hw.section_zero N hψ hχ hi)
    (fun _ ht _ _ hl => (hw.helm_test q).strip_mass hψ hχ ξ hp ht (by omega) (by omega))
    (fun _ ht _ _ hl => hw.strip_energy hψ hχ ξ hX' hs hd ht (by omega) (by omega))
  exact hh.trans_eq (factor_error _ _ _ _ _ _ _)


section Rates
variable {ι : Type*} {k W q B U V ξ : ι → ℝ} {d : ℕ} {A : ℝ}

theorem advanceError_growth (N : ℕ) (hk : ∀ i, 1 ≤ k i) (hX : Growth k 2 W)
    (hA : 0 ≤ A) (hξ : Growth k 1 ξ) (hq : Growth k 1 q) (hp : Rapid k B)
    (hc : Growth k d U) (hd : Growth k d V) :
    Growth k (3+(2+d*2)) (fun i => advanceError N A (W i) (q i) (ξ i) (B i) (U i) (V i)) := by
  let e := 2+d*2
  have hs : Growth k e (fun i => W i^N * B i^2) := by
    have ht := (hp.pow_two.mul (hX.pow N)).bounded
    simp_rw [mul_comm (B _ ^2)] at ht
    exact ht.raise hk (Nat.zero_le e)
  have hm : Growth k e (fun i => (W i+2)*U i^2 + 2*V i^2) :=
    ((hX.add ((Growth.constant k (show (0:ℝ) ≤ 2 by norm_num)).raise hk
      (by decide : 0 ≤ (2:ℕ)))).mul (hc.pow 2)).add
      (((hd.pow 2).scale (show (0:ℝ) ≤ 2 by norm_num)).raise hk (by omega))
  have hπ := (Growth.constant k Real.pi_pos.le).raise hk (by decide : 0 ≤ (1:ℕ))
  have h₁ := (Growth.constant k zero_le_one).raise hk (by decide : 0 ≤ (1:ℕ))
  have hl := ((hπ.add hξ).add hq).add h₁
  have hq' : Growth k 3 (fun i => 64+2*(π+ξ i+q i+1)^2*q i) :=
    ((Growth.constant k (by norm_num : (0:ℝ) ≤ 64)).raise hk (by decide : 0 ≤ (3:ℕ))).add
      (((hl.pow 2).scale (by norm_num : (0:ℝ) ≤ 2)).mul hq)
  have ht := hq'.mul
    ((hs.scale (show (0:ℝ) ≤ 4 by norm_num)).add
      (((hs.add hm).scale (show (0:ℝ) ≤ (90+16*A)^N by positivity)).scale
        (show (0:ℝ) ≤ 18 by norm_num)))
  exact (ht.add (hm.raise hk
    (by omega))).scale (by positivity)

end Rates

#print axioms factor_error
#print axioms Patch.section_zero
#print axioms Patch.strip_advance
#print axioms advanceError_growth
end Helmholtz.Instability.P1Strip
