import Helmholtz.P1S5Profile
import Helmholtz.P1S5Joint
import Helmholtz.P1S5Zoom

/-!
Class C. Lemma 5.5, source/main.tex 1640–1659.
Exact identities for the pair of points, including on the diagonal.
The reference pair alone must have positive separation.
-/
noncomputable section
namespace Helmholtz.P1S5Polar
open Helmholtz.Data Metric Set
set_option maxHeartbeats 1100000

def radius (p : Joint) : ℝ := ‖p.2-p.1‖

def coords (p : Joint) : Polar := (p.1,radius p,(radius p)⁻¹ • (p.2-p.1))

def kernel (F : Polar → ℝ) (p : Joint) : ℝ := radius p * F (coords p)

variable {p : Joint} {R : ℝ}

theorem radius_pos (hp : p.1 ≠ p.2) : 0 < radius p :=
  norm_pos_iff.mpr (sub_ne_zero.mpr hp.symm)

theorem coords_norm (hp : p.1 ≠ p.2) : ‖(coords p).2.2‖ = 1 := by
  have h := radius_pos hp
  change ‖(radius p)⁻¹ • (p.2-p.1)‖ = 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact inv_mul_cancel₀ h.ne'

theorem coords_mem (hp : p.1 ≠ p.2) (hx : ‖p.1‖ ≤ R) (hr : radius p ≤ R) :
    coords p ∈ domain R := by
  refine ⟨?_,⟨(radius_pos hp).le,hr⟩,?_⟩
  · simpa [coords,mem_closedBall] using hx
  simpa [mem_sphere] using coords_norm hp

theorem delta_zoom (p q : Joint) :
    delta (zoom (coords p) p (radius p) q) = (radius p)⁻¹ • (q.2-q.1) := by
  change (radius p)⁻¹ • (p.2-p.1) + (radius p)⁻¹ • (q.2-p.2) -
    (radius p)⁻¹ • (q.1-p.1) = _
  rw [← smul_add,← smul_sub]
  congr 1
  abel

theorem Q_zoom (p q : Joint) :
    Q (zoom (coords p) p (radius p) q) = (radius p)⁻¹ * radius q := by
  have h : 0 ≤ radius p := norm_nonneg _
  rw [Q,delta_zoom,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rfl

theorem T_zoom (hp : p.1 ≠ p.2) (q : Joint) :
    T (zoom (coords p) p (radius p) q) = coords q := by
  have h := (radius_pos hp).ne'
  rw [T,Q_zoom,delta_zoom]
  change (p.1 + radius p • ((radius p)⁻¹ • (q.1-p.1)),
    radius p * ((radius p)⁻¹ * radius q),
    ((radius p)⁻¹ * radius q)⁻¹ • ((radius p)⁻¹ • (q.2-q.1))) = _
  rw [smul_inv_smul₀ h,show p.1 + (q.1-p.1) = q.1 by abel,mul_inv_cancel_left₀ h,
    mul_inv_rev,inv_inv,smul_smul,mul_assoc,mul_inv_cancel₀ h,mul_one]
  rfl

theorem kernel_zoom (hp : p.1 ≠ p.2) (F : Polar → ℝ) :
    kernel F = fun q => radius p •
      ((fun u => Q u * F (T u)) (zoom (coords p) p (radius p) q)) := by
  funext q
  simp only [smul_eq_mul,Q_zoom,T_zoom hp,kernel,← mul_assoc,
    mul_inv_cancel₀ (radius_pos hp).ne',one_mul]

#print axioms radius_pos
#print axioms coords_norm
#print axioms coords_mem
#print axioms delta_zoom
#print axioms Q_zoom
#print axioms T_zoom
#print axioms kernel_zoom
end Helmholtz.P1S5Polar
end
