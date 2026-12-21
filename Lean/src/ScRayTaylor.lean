import ScAngularNormal

/-!
Lemma 4.4, lines 1001–1007. Uniform velocity and
acceleration bounds on nonunit energy regions under C¹
control of m, then the two-sided Taylor estimate.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


variable {m : Fn} {X P : ℝ → Plane} {C B : ℝ}

def speedCap (B C : ℝ) := 2*B*C
def accelCap (B C : ℝ) := 2*(speedCap B C)^2*C^2

theorem speed_uniform (hd : Differentiable ℝ m) (hb : Bounds m C)
    (ho : solves m X P) (hp : ‖P 0‖ ≤ B) (t : ℝ) :
    ‖velocity m X P t‖ ≤ speedCap B C := by
  have hC := zero_lt_one.trans_le hb.one
  have hB := (norm_nonneg _).trans hp
  have hE : energy m X P 0 ≤ B^2*C := by
    rw [energy,div_eq_mul_one_div]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp 2) (hb.inv _)
      (one_div_nonneg.mpr (hb.pos _).le) (sq_nonneg _)
  have hm := hb.pos (X t)
  apply le_of_sq_le_sq _ (by unfold speedCap; positivity)
  rw [Helmholtz.Nontrapping.EscapeGraph.velocity,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mass_anywhere hd hb.pos ho rfl]
  calc
    _ = 4*energy m X P 0*(1/m (X t)) := by field_simp [hm.ne'] <;> ring
    _ ≤ 4*(B^2*C)*C := mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num))
      (hb.inv _) (by positivity) (by positivity)
    _ = _ := by unfold speedCap; ring

theorem force_size (hb : Bounds m C) (x : Plane) : ‖force m x‖ ≤ C^2 := by
  let v := force m x
  have hC := zero_lt_one.trans_le hb.one
  have hm := hb.pos x
  have hs : ‖v‖^2 ≤ C^2*‖v‖ := by
    rw [← real_inner_self_eq_norm_sq,show inner ℝ v v =
      (1/m x) * fderiv ℝ m x v from force_inner m x v]
    calc
      _ ≤ (1/m x) * (C*‖v‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (le_abs_self _).trans (((fderiv ℝ m x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hb.grad _) (norm_nonneg _)))
      _ ≤ C*(C*‖v‖) := mul_le_mul_of_nonneg_right (hb.inv x) (by positivity)
      _ = _ := by ring
  change ‖v‖ ≤ C^2
  rcases (norm_nonneg v).eq_or_lt with h | h
  · rw [← h]; positivity
  rw [sq] at hs
  exact le_of_mul_le_mul_right hs h

def acceleration (m : Fn) (x v : Plane) :=
  (‖v‖^2/2) • force m x - (fderiv ℝ m x v / m x) • v

theorem acceleration_size (hb : Bounds m C) {x v : Plane}
    (hv : ‖v‖ ≤ speedCap B C) : ‖acceleration m x v‖ ≤ accelCap B C := by
  have hC := zero_lt_one.trans_le hb.one
  have hm := hb.pos x
  have hf : |fderiv ℝ m x v / m x| ≤ (C*‖v‖)*C := by
    rw [abs_div,abs_of_pos hm,div_eq_mul_one_div]
    exact mul_le_mul (((fderiv ℝ m x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hb.grad _) (norm_nonneg _))) (hb.inv _)
        (by positivity) (by positivity)
  unfold acceleration
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ‖v‖^2/2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (force_size hb x) (by positivity))
    (mul_le_mul_of_nonneg_right hf (norm_nonneg v))).trans ?_
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (sq_nonneg C)
  unfold accelCap
  nlinarith only [hs,mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg C)]


theorem vector_taylor_right {v a : ℝ → Plane} {A t : ℝ}
    (ht : 0 ≤ t) (hX : ∀ u, HasDerivAt X (v u) u)
    (hv : ∀ u, HasDerivAt v (a u) u) (ha : ∀ u, ‖a u‖ ≤ A) :
    ‖X t-X 0-t • v 0‖ ≤ A*t^2/2 := by
  let w := X t-X 0-t • v 0
  have hw := norm_nonneg w
  have hF (u : ℝ) (_ : u ∈ Icc 0 t) :
      HasDerivAt (fun s ↦ -inner ℝ w (X s)) (-inner ℝ w (v u)) u :=
    ((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt u (hX u)).neg
  have hG (u : ℝ) (_ : u ∈ Icc 0 t) :
      HasDerivAt (fun s ↦ -inner ℝ w (v s)) (-inner ℝ w (a u)) u :=
    ((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt u (hv u)).neg
  have hl (u : ℝ) (_ : u ∈ Icc 0 t) : -(‖w‖*A) ≤ -inner ℝ w (a u) :=
    neg_le_neg ((real_inner_le_norm w (a u)).trans
      (mul_le_mul_of_nonneg_left (ha u) hw))
  have h := one_sided_taylor ht (v := fun u ↦ -inner ℝ w (v u))
    (w := fun u ↦ -inner ℝ w (a u)) hF hG hl
  have hs : ‖w‖^2 ≤ ‖w‖*(A*t^2/2) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ w (X t-X 0-t • v 0) ≤ _
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right]
    linarith only [h]
  change ‖w‖ ≤ _
  rcases hw.eq_or_lt with hz | hp
  · have hA := (norm_nonneg _).trans (ha 0)
    rw [← hz]
    positivity
  rw [sq] at hs
  exact le_of_mul_le_mul_left hs hp

theorem ray_taylor (hd : Differentiable ℝ m) (hb : Bounds m C)
    (ho : solves m X P) (hp : ‖P 0‖ ≤ B) (t : ℝ) :
    ‖X t-X 0-t • velocity m X P 0‖ ≤ accelCap B C*t^2/2 := by
  let v := velocity m X P
  let a := fun s ↦ acceleration m (X s) (v s)
  have hX (u : ℝ) : HasDerivAt X (v u) u := (ho u).1
  have hv (u : ℝ) : HasDerivAt v (a u) u := projected_acceleration hd hb.pos ho u
  have ha (u : ℝ) : ‖a u‖ ≤ accelCap B C :=
    acceleration_size hb (speed_uniform hd hb ho hp u)
  rcases le_total 0 t with ht | ht
  · exact vector_taylor_right ht hX hv ha
  have hn (u : ℝ) : HasDerivAt (fun r : ℝ ↦ -r) (-1) u := (hasDerivAt_id' u).neg
  have hr (u : ℝ) : HasDerivAt (fun s ↦ X (-s)) (-v (-u)) u := by
    simpa only [Function.comp_def,neg_smul,one_smul] using (hX (-u)).scomp u (hn u)
  have hr' (u : ℝ) : HasDerivAt (fun s ↦ -v (-s)) (a (-u)) u := by
    simpa only [Function.comp_def,neg_smul,one_smul,neg_neg] using!
      ((hv (-u)).scomp u (hn u)).neg
  have h := vector_taylor_right (neg_nonneg.mpr ht)
    (v := fun s ↦ -v (-s)) (a := fun s ↦ a (-s)) hr hr' (fun u ↦ ha (-u))
  simpa only [neg_neg,neg_zero,neg_smul,smul_neg,neg_sq] using h

#print axioms speed_uniform
#print axioms force_size
#print axioms acceleration_size
#print axioms vector_taylor_right
#print axioms ray_taylor

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
