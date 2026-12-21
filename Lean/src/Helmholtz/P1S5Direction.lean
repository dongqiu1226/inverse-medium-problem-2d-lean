import Helmholtz.Concentration

/-!
Class C. Lemma 5.9, source/main.tex 3011–3018, 3072–3081.
The real derivative in p is a multiple of e₂. On the graph p = p₀
the angular slope derivative is parallel to (1,-z₁). Each derivative
of the cone profile can therefore be estimated in its given operator norm.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Real
set_option maxHeartbeats 1350000

def up : Plane := !₂[0,1]
def along (z : Plane) : Plane := !₂[1,-z 0]
def test (G : Plane → ℂ) {n : ℕ} (v : Fin n → Plane) (x : Plane) :=
  iteratedFDeriv ℝ n G x v

def Radius (G : Plane → ℂ) (D : ℕ) (B : ℝ) :=
  ∀ i ≤ D, ∀ x : Plane, ‖iteratedFDeriv ℝ i G x‖ ≤
    B * ((1+|x 0|+|x 1|)^D)⁻¹

variable {D n : ℕ} {G : Plane → ℂ} {B : ℝ}

theorem up_norm : ‖up‖ ≤ 2 := by
  have he : ‖up‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    change ‖(0:ℝ)‖^2 + ‖(1:ℝ)‖^2 = _
    norm_num
  nlinarith [norm_nonneg up]

theorem along_norm {z : Plane} (hz : ‖z‖ ≤ 1) : ‖along z‖ ≤ 2 := by
  have he : ‖along z‖^2 = 1+‖z 0‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    change ‖(1:ℝ)‖^2 + ‖-z 0‖^2 = _
    simp
  nlinarith [norm_nonneg (along z),pow_le_pow_left₀ (norm_nonneg _)
    ((PiLp.norm_apply_le z 0).trans hz) 2]

theorem cons_bound {v : Fin n → Plane} {d : Plane} (hd : ‖d‖ ≤ 2)
    (hv : ∀ i, ‖v i‖ ≤ 2) : ∀ i, ‖(Fin.cons d v : Fin (n+1) → Plane) i‖ ≤ 2 := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using hd
  | succ i => simpa using hv i

theorem radius_bound (hG : Radius G D B) (hn : n ≤ D)
    {v : Fin n → Plane} (hv : ∀ i, ‖v i‖ ≤ 2) (x : Plane) :
    ‖test G v x‖ ≤ B * ((1+|x 0|+|x 1|)^D)⁻¹ * 2^n := by
  have hu : ‖v‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr hv
  exact ((iteratedFDeriv ℝ n G x).le_opNorm_mul_pow_of_le hu).trans
    (mul_le_mul_of_nonneg_right (hG n hn x) (by positivity))

theorem along_test (hG : ContDiff ℝ D G) (hn : n < D)
    {x : ℝ → Plane} {d : Plane} {c t : ℝ} (hx : HasDerivAt x (c • d) t)
    (v : Fin n → Plane) : HasDerivAt (fun u => test G v (x u))
      (c • test G (Fin.cons d v) (x t)) t := by
  have he : DifferentiableAt ℝ (iteratedFDeriv ℝ n G) (x t) :=
    hG.differentiable_iteratedFDeriv (by exact_mod_cast hn) (x t)
  have hh := (he.continuousMultilinear_apply_const v).hasFDerivAt.comp_hasDerivAt t hx
  unfold test
  rw [he.iteratedFDeriv_succ_apply_left',Fin.tail_cons,Fin.cons_zero]
  rw [map_smul] at hh
  exact hh

#print axioms up_norm
#print axioms along_norm
#print axioms cons_bound
#print axioms radius_bound
#print axioms along_test
end Helmholtz.P1S5Cone
end
