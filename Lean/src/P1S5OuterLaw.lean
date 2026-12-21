import OpticalPaths

/-!
Class C. Lemma 5.9, source/main.tex 3221–3231.
Isolated physical ray estimates adapted from OuMetric, OuEuler, OuDualDifference, OuAcceleration.
The independent argument avoids the wave and field dependencies.
-/
/-! Lemma 5.9, 3124–3127 and 3221–3224.
The metric smallness is measured in physical Cartesian coordinates.
The coefficient bound is uniform on the plane. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

abbrev Medium := Plane → ℝ

def closeTwo (n : Medium) (e : ℝ) : Prop :=
  ContDiff ℝ 2 n ∧ ∀ x, |n x - 1| ≤ e ∧ ‖fderiv ℝ n x‖ ≤ e ∧
    ‖fderiv ℝ (fderiv ℝ n) x‖ ≤ e

variable {n : Medium} {e d : ℝ}

theorem closeTwo.mono (hn : closeTwo n e) (he : e ≤ d) : closeTwo n d := by
  refine ⟨hn.1,fun x ↦ ?_⟩
  exact ⟨(hn.2 x).1.trans he,(hn.2 x).2.1.trans he,(hn.2 x).2.2.trans he⟩

theorem closeTwo.sign (hn : closeTwo n e) : 0 ≤ e :=
  (abs_nonneg _).trans (hn.2 0).1

theorem closeTwo.range (hn : closeTwo n e) (he : e ≤ 1/2) (x : Plane) :
    1/2 ≤ n x ∧ n x ≤ 2 := by
  have h := abs_le.mp (hn.2 x).1
  constructor <;> linarith

theorem closeTwo.sqrt_range (hn : closeTwo n e) (he : e ≤ 1/2) (x : Plane) :
    1/2 ≤ Real.sqrt (n x) ∧ Real.sqrt (n x) ≤ 2 := by
  obtain ⟨hl,hu⟩ := hn.range he x
  have hs := Real.sq_sqrt (show 0 ≤ n x by linarith)
  have h := Real.sqrt_nonneg (n x)
  constructor <;> nlinarith

theorem closeTwo.first (hn : closeTwo n e) (x y : Plane) :
    |n x - n y| ≤ e*‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hn.1.differentiable (by norm_num) z) (fun z _ ↦ (hn.2 z).2.1)
    (mem_univ y) (mem_univ x)

theorem closeTwo.second (hn : closeTwo n e) (x y : Plane) :
    ‖fderiv ℝ n x - fderiv ℝ n y‖ ≤ e*‖x-y‖ := by
  have h : ContDiff ℝ 1 (fderiv ℝ n) := hn.1.fderiv_right (by norm_num)
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ h.differentiable (by norm_num) z) (fun z _ ↦ (hn.2 z).2.2)
    (mem_univ y) (mem_univ x)

theorem closeTwo.apply (hn : closeTwo n e) (x v : Plane) :
    |fderiv ℝ n x v| ≤ e*‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ n x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hn.2 x).2.1 (norm_nonneg _))

theorem closeTwo.apply_diff (hn : closeTwo n e) (x y u : Plane) :
    |fderiv ℝ n x u - fderiv ℝ n y u| ≤ e*‖x-y‖*‖u‖ := by
  rw [← Real.norm_eq_abs,← sub_apply]
  exact ((fderiv ℝ n x - fderiv ℝ n y).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (hn.second x y) (norm_nonneg _))

#print axioms closeTwo.mono
#print axioms closeTwo.sign
#print axioms closeTwo.range
#print axioms closeTwo.sqrt_range
#print axioms closeTwo.first
#print axioms closeTwo.second
#print axioms closeTwo.apply
#print axioms closeTwo.apply_diff
end Helmholtz.Concentration.P1S5Geometry
end

/-! Lemma 5.9, 3221–3224. The Euler equation for n |dx|² in dual form.
Test against the acceleration itself, so no identification of dual
coordinates or auxiliary orthonormal frame is required. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

def opticalLaw (n : Medium) (x v a : Plane) : Prop :=
  ∀ u : Plane, (2*n x) * inner ℝ a u =
    fderiv ℝ n x u * ‖v‖^2 - 2*fderiv ℝ n x v * inner ℝ v u

theorem self_test {n : Medium} {x a : Plane} {K : ℝ}
    (hn : 1/2 ≤ n x) (hk : 0 ≤ K)
    (h : ∀ u, |2*n x * inner ℝ a u| ≤ K*‖u‖) :
    ‖a‖ ≤ K := by
  by_cases ha : a = 0
  · simpa [ha] using hk
  have hp := norm_pos_iff.mpr ha
  have hb := h a
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg
    (mul_nonneg (by linarith) (sq_nonneg _))] at hb
  have hlt : ‖a‖^2 ≤ 2*n x*‖a‖^2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  exact le_of_mul_le_mul_right (by nlinarith) hp

theorem euler_bound {n : Medium} {e : ℝ} (hn : closeTwo n e) (he : e ≤ 1/2)
    {x v a : Plane} (h : opticalLaw n x v a) :
    ‖a‖ ≤ 3*e*‖v‖^2 := by
  have he' := hn.sign
  apply self_test (hn.range he x).1 (by positivity)
  intro u
  rw [h]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖v‖),abs_of_pos
    (show (0:ℝ) < 2 by norm_num)]
  have h1 := mul_le_mul_of_nonneg_right (hn.apply x u) (sq_nonneg ‖v‖)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hn.apply x v)
    (show (0:ℝ) ≤ 2 by norm_num)) (abs_real_inner_le_norm v u) (abs_nonneg _)
    (by positivity)
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem opticalLaw.scale {n : Medium} {x v a : Plane}
    (h : opticalLaw n x v a) (c : ℝ) :
    opticalLaw n x (c • v) ((c^2) • a) := by
  intro u
  rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    map_smul,smul_eq_mul,real_inner_smul_left]
  linear_combination c^2 * h u

theorem square_diff_bound {v w : Plane} {V : ℝ} (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ V) :
    |‖v‖^2 - ‖w‖^2| ≤ 2*V*‖v-w‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hv' : 0 ≤ V := (norm_nonneg _).trans hv
  have hd := abs_norm_sub_norm_le v w
  nlinarith [mul_le_mul (show ‖v‖+‖w‖ ≤ 2*V by linarith) hd (abs_nonneg _) (by positivity)]

theorem unit_control {u v : Plane} {V : ℝ} (hv : ‖v‖ ≤ V) :
    |inner ℝ v u| ≤ V*‖u‖ :=
  (abs_real_inner_le_norm v u).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

#print axioms self_test
#print axioms euler_bound
#print axioms opticalLaw.scale
#print axioms square_diff_bound
#print axioms unit_control
end Helmholtz.Concentration.P1S5Geometry
end

/-! Lemma 5.9, 3221–3224. The perturbation of the geodesic vector
field is small in Lipschitz norm on every fixed velocity ball. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {e V P : ℝ} {x y v w a b : Plane}

theorem forward_term (hn : closeTwo n e) (hV : 1 ≤ V)
    (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ V) (hp : ‖x-y‖ ≤ P) (hq : ‖v-w‖ ≤ P)
    (u : Plane) :
    |fderiv ℝ n x u*‖v‖^2 - fderiv ℝ n y u*‖w‖^2| ≤
      3*e*P*V^2*‖u‖ := by
  have he := hn.sign
  have hp' := (norm_nonneg _).trans hp
  have hV' : 0 ≤ V := by linarith
  rw [show fderiv ℝ n x u*‖v‖^2 - fderiv ℝ n y u*‖w‖^2 =
      (fderiv ℝ n x u - fderiv ℝ n y u)*‖v‖^2 +
        fderiv ℝ n y u*(‖v‖^2-‖w‖^2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖v‖)]
  have h1 := (hn.apply_diff x y u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp he) (norm_nonneg _))
  have h2 := (square_diff_bound hv hw).trans
    (mul_le_mul_of_nonneg_left hq (by positivity))
  have h3 := mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (sq_nonneg _) (by positivity)
  have h4 := mul_le_mul (hn.apply y u) h2 (abs_nonneg _) (by positivity)
  refine (add_le_add h3 h4).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (show V ≤ V^2 by nlinarith)
    (by positivity : 0 ≤ 2*e*P*‖u‖)]

theorem paired_velocity (hn : closeTwo n e) (hV : 1 ≤ V)
    (hv : ‖v‖ ≤ V) (hp : ‖x-y‖ ≤ P) (hq : ‖v-w‖ ≤ P) :
    |fderiv ℝ n x v - fderiv ℝ n y w| ≤ 2*e*P*V := by
  have he := hn.sign
  have hp' := (norm_nonneg _).trans hp
  have h1 := (hn.apply_diff x y v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hp he) hv (norm_nonneg _) (by positivity))
  have h2 := (hn.apply y (v-w)).trans (mul_le_mul_of_nonneg_left hq he)
  rw [map_sub] at h2
  refine (abs_sub_le _ (fderiv ℝ n y v) _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith [le_mul_of_one_le_right (mul_nonneg he hp') hV]

theorem velocity_term (hn : closeTwo n e) (hV : 1 ≤ V)
    (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ V) (hp : ‖x-y‖ ≤ P) (hq : ‖v-w‖ ≤ P)
    (u : Plane) :
    |fderiv ℝ n x v * inner ℝ v u - fderiv ℝ n y w * inner ℝ w u| ≤
      3*e*P*V^2*‖u‖ := by
  have he := hn.sign
  have hp' := (norm_nonneg _).trans hp
  have hV' : 0 ≤ V := by linarith
  rw [show fderiv ℝ n x v * inner ℝ v u - fderiv ℝ n y w * inner ℝ w u =
      (fderiv ℝ n x v - fderiv ℝ n y w)*inner ℝ v u +
      fderiv ℝ n y w * inner ℝ (v-w) u by rw [inner_sub_left]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul (paired_velocity hn hV hv hp hq) (unit_control (u:=u) hv)
    (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul ((hn.apply y w).trans (mul_le_mul_of_nonneg_left hw he))
    (unit_control (u:=u) hq) (abs_nonneg _) (by positivity)
  refine (add_le_add h1 h2).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (show V ≤ V^2 by nlinarith)
    (by positivity : 0 ≤ e*P*‖u‖)]

#print axioms forward_term
#print axioms paired_velocity
#print axioms velocity_term
end Helmholtz.Concentration.P1S5Geometry
end

/-! Lemma 5.9. The Lipschitz constant below tends to zero with the
same C² norm as in the paper. It is independent of the inner endpoints. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation

variable {n : Medium} {e V P : ℝ} {x y v w a b : Plane}

theorem coefficient_term (hn : closeTwo n e) (he : e ≤ 1/2)
    (hw : ‖w‖ ≤ V) (hp : ‖x-y‖ ≤ P) (hb : opticalLaw n y w b) (u : Plane) :
    |(n x - n y) * inner ℝ b u| ≤ (3/2)*e*P*V^2*‖u‖ := by
  have he0 := hn.sign
  have hp' := (norm_nonneg _).trans hp
  have hb' := (euler_bound hn he hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
  rw [abs_mul]
  refine (mul_le_mul ((hn.first _ _).trans (mul_le_mul_of_nonneg_left hp he0))
    (unit_control hb') (abs_nonneg _) (by positivity)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3*e*P*V^2*‖u‖)]

theorem acceleration_diff (hn : closeTwo n e) (he : e ≤ 1/2) (hV : 1 ≤ V)
    (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ V) (hp : ‖x-y‖ ≤ P) (hq : ‖v-w‖ ≤ P)
    (ha : opticalLaw n x v a) (hb : opticalLaw n y w b) :
    ‖a-b‖ ≤ 12*e*V^2*P := by
  have he' := hn.sign
  have hp' := (norm_nonneg _).trans hp
  apply self_test (hn.range he x).1 (by positivity)
  intro u
  let X := fderiv ℝ n x u * ‖v‖^2 - fderiv ℝ n y u * ‖w‖^2
  let Y := fderiv ℝ n x v * inner ℝ v u - fderiv ℝ n y w * inner ℝ w u
  let Z := (n x - n y) * inner ℝ b u
  have hi : 2*n x * inner ℝ (a-b) u = X - 2*Y - 2*Z := by
    unfold X Y Z
    rw [inner_sub_left]
    linear_combination ha u - hb u
  have hX := abs_le.mp (forward_term hn hV hv hw hp hq u)
  have hY := abs_le.mp (velocity_term hn hV hv hw hp hq u)
  have hZ := abs_le.mp (coefficient_term hn he hw hp hb u)
  rw [hi,abs_le]
  unfold X Y Z
  constructor <;> linarith

#print axioms coefficient_term
#print axioms acceleration_diff
end Helmholtz.Concentration.P1S5Geometry
end
