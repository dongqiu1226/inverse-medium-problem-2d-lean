import CoWeakInterior

/- Construct the graph norm input to flatInterior using the same
coefficient n as in the outgoing resolvent, with (hk)² ≤ b². -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Concentration.Virial

theorem times_medium {n : Medium} {D : ℝ} (hn : Continuous n)
    (hb : ∀ x, |n x| ≤ D) (w : Space) :
    ∃ f : Space, (∀ᵐ x : Plane, f x = (n x:ℂ)*w x) ∧ ‖f‖ ≤ D*‖w‖ := by
  have hd := (abs_nonneg _).trans (hb 0)
  let a : Wave := fun x => (n x:ℂ)*w x
  have ha : AEStronglyMeasurable a volume :=
    (Complex.continuous_ofReal.comp hn).aestronglyMeasurable.mul (Lp.memLp w).1
  have hp (x : Plane) : ‖a x‖ ≤ D*‖w x‖ := by
    rw [show a x = (n x:ℂ)*w x from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have hi : MemLp a 2 volume := by
    apply (Lp.memLp ((D:ℂ) • w)).mono ha
    filter_upwards [Lp.coeFn_smul (D:ℂ) w] with x hx
    rw [hx,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
    exact hp x
  refine ⟨hi.toLp _,hi.coeFn_toLp,dominated_signal hd ?_⟩
  filter_upwards [hi.coeFn_toLp] with x hx
  rw [hx]
  exact hp x

theorem lap_representative {n : Medium} {D b h k L : ℝ}
    {w f : Space} {d F : Wave}
    (hn : Continuous n) (hb : ∀ x, |n x| ≤ D)
    (hh : 0 < h) (hk : 0 < k) (hu : h*k ≤ b)
    (hw : agreesOn d w L) (hf : ∀ᵐ x : Plane, f x = F x) :
    ∃ B : Space, agreesOn (lapSource h k n d F) B L ∧
      ‖B‖ ≤ b^2*(D*‖w‖ + ‖f‖) := by
  obtain ⟨G,hG,he⟩ := times_medium hn hb w
  let A : ℂ := (((h*k)^2:ℝ):ℂ)
  refine ⟨A • (G+f),?_,?_⟩
  · filter_upwards [hG,hw,hf,Lp.coeFn_smul A (G+f),Lp.coeFn_add G f]
      with x hx hx' hy he' ha
    intro hz
    rw [he',Pi.smul_apply,ha,Pi.add_apply,hx,hx' hz,hy,smul_eq_mul]
    rfl
  rw [norm_smul,show ‖A‖ = (h*k)^2 by
    unfold A
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]]
  exact mul_le_mul (pow_le_pow_left₀ (mul_pos hh hk).le hu 2)
    ((norm_add_le _ _).trans (add_le_add he le_rfl)) (norm_nonneg _) (sq_nonneg _)

def gainH2 (A D b C Q : ℝ) := A * (C*b*Q + b^2*(D*(C*b*Q)+Q))

theorem combined_gain {A D b C Q h : ℝ} {w f B : Space} {g : CircleL2}
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hq : 0 ≤ Q) (hh : 0 < h) (hs : h ≤ 1)
    (hw : ‖w‖ ≤ (C*b*Q)*h^(1+mu)*‖g‖) (hf : ‖f‖ ≤ Q*h^(2+mu)*‖g‖)
    (hB : ‖B‖ ≤ b^2*(D*‖w‖ + ‖f‖)) :
    A*(‖w‖+‖B‖) ≤ gainH2 A D b C Q*h^(1+mu)*‖g‖ := by
  have hf' : ‖f‖ ≤ Q*h^(1+mu)*‖g‖ := by
    apply hf.trans
    rw [(power_source hh).1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hs) hq)
      (norm_nonneg _)
  have hh' := hB.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hw hd) hf') (sq_nonneg b))
  apply (mul_le_mul_of_nonneg_left (add_le_add hw hh') ha).trans_eq
  unfold gainH2
  ring

#print axioms times_medium
#print axioms lap_representative
#print axioms combined_gain
end Helmholtz.Paper.SmoothRows
end
