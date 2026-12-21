import Helmholtz.P1S6StripMass

/-! Section 6. A half turn from pointwise control of the local PDE, the field and one derivative. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {n j l : ℕ} {C D X t : ℝ}

theorem Patch.strip_energy (hw : Patch w) (hψ : Test ψ) (hχ : Test χ) (ξ : ℝ) (hX : 0 ≤ X)
    (hs : OnStrip ψ χ w C) (hd : OnStrip ψ χ (dy w) D) (ht : t ∈ Icc (0:ℝ) π)
    (hj : j ≤ n) (hl : l ≤ n) :
    energy X (row ξ (jet ψ j) (mask (jet χ l) (travel t w))) ≤
      cost ψ χ n * ((X+2)*C^2 + 2*D^2) := by
  have ha := hw.strip_mass hψ hχ ξ hs ht hj (Nat.succ_le_succ hl)
  have hb := hw.py.strip_mass hψ hχ ξ hd ht hj (Nat.le_succ_of_le hl)
  have hc := hw.strip_mass hψ hχ ξ hs ht hj (Nat.le_succ_of_le hl)
  have ht₁ := (hw.travel_patch t).masked (hχ.jet_test (l+1))
  have ht₂ := (hw.py.travel_patch t).masked (hχ.jet_test l)
  have hu := (ht₁.row_test ξ (hψ.jet_test j)).mass_add (ht₂.row_test ξ (hψ.jet_test j))
  have he : deriv (row ξ (jet ψ j) (mask (jet χ l) (travel t w))) = fun y =>
      row ξ (jet ψ j) (mask (jet χ (l+1)) (travel t w)) y +
      row ξ (jet ψ j) (mask (jet χ l) (travel t (dy w))) y := by
    rw [((hw.travel_patch t).masked (hχ.jet_test l)).row_deriv ξ (hψ.jet_test j),
      (hw.travel_patch t).mask_dy (hχ.jet_test l), hw.travel_dy]
    funext y
    exact slice_add ξ (hψ.jet_test j) (ht₁.lineX y).smooth.continuous
      (ht₂.lineX y).smooth.continuous
  rw [energy,he]
  linarith [mul_le_mul_of_nonneg_left hc hX]

def stripError (N : ℕ) (A X q B C D : ℝ) :=
  let M := (X+2)*C^2 + 2*D^2
  75^N * ((64+2*π^2*q) * (4*(X^N * B^2) + 18*((90+16*A)^N * (X^N * B^2 + M))) + 4*M)

theorem Patch.strip_half_turn {A q ξ B : ℝ} (N : ℕ) (hw : Patch w)
    (hψ : Test ψ) (hχ : Test χ) (hX : 1 ≤ X) (hA : 0 ≤ A) (hx : X ≤ ξ^2) (hy : ξ^2 ≤ A*X)
    (hq : 0 ≤ q) (hξ : 2 ≤ ξ) (he : Elliptic q ξ X (tsupport (deriv χ)))
    (hp : OnStrip ψ χ (helm q w) B) (hs : OnStrip ψ χ w C) (hd : OnStrip ψ χ (dy w) D) :
    X^N * mass (row ξ ψ (delta q (mask χ w))) ≤
      cost ψ χ (4*N+2) * stripError N A X q B C D := by
  have hX' : 0 ≤ X := by linarith
  have hcost := cost_nonneg ψ χ (4*N+2)
  have hb : 0 ≤ cost ψ χ (4*N+2) * B^2 := by positivity
  have hm : 0 ≤ cost ψ χ (4*N+2) * ((X+2)*C^2 + 2*D^2) := by positivity
  have hh := hw.local_half_turn N hψ hχ hX hA hx hy hq hξ he hb hm
    (fun _ ht _ _ hl => (hw.helm_test q).strip_mass hψ hχ ξ hp ht (by omega) (by omega))
    (fun _ ht _ _ hl => hw.strip_energy hψ hχ ξ hX' hs hd ht (by omega) (by omega))
  exact hh.trans_eq (by unfold stripError; ring)

#print axioms Patch.strip_energy
#print axioms Patch.strip_half_turn
end Helmholtz.Instability.P1Strip
