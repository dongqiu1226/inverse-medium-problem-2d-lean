import GeReciprocal

/-!
Appendix B.2, lines 2989–2996. Classification C.
Derive the acceleration with constant optical speed from the real
canonical equations. Distinguish optical time from the scalar metric
parameter. The only reciprocal is the strictly positive metric.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def velocityRay (p : Trajectory) (g : Multiplier) (t s : ℝ) : Plane :=
  g t s • p t s

def speedSq (v : Plane) := v 0*v 0 + v 1*v 1
def pairGrad (v : Plane) (u : Fin 2 → ℝ) := v 0*u 0 + v 1*u 1
def metricGrad (M : MetricFamily) (x : Plane) (s : ℝ) (l : Fin 2) :=
  fderiv ℝ (familyAt M s) x (basisVec l)
def numer (v : Plane) (u : Fin 2 → ℝ) (l : Fin 2) :=
  (1/2)*speedSq v*u l - pairGrad v u * v l

def acceleration (M : MetricFamily) (x p : Trajectory) (g : Multiplier)
    (t s : ℝ) (l : Fin 2) :=
  (M (x t s) s)⁻¹ * numer (velocityRay p g t s) (metricGrad M (x t s) s) l

variable {M : MetricFamily} {z z' : Plane} {x p : Trajectory} {g : Multiplier}
  {t s : ℝ} {J : ℕ}

theorem velocity_sq (v : Plane) : speedSq v = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [speedSq,sq]

theorem spatial_pair (M : MetricFamily) (z v : Plane) (s : ℝ) :
    fderiv ℝ (familyAt M s) z v = pairGrad v (metricGrad M z s) := by
  simpa only [pairGrad,metricGrad,map_add,map_smul,smul_eq_mul] using
    (congrArg (fderiv ℝ (familyAt M s) z) (basis_expand v)).symm

theorem RayC.time_diff (hg : RayC (J+2) g) (ht : t ∈ seg)
    (hs : s ∈ Window) : DifferentiableAt ℝ (fun u ↦ g u s) t := by
  have hp : ContDiff ℝ (J+2 : ℕ) (fun u : ℝ ↦ (u,s)) := contDiff_id.prodMk contDiff_const
  exact ((hg t ht s hs).comp (f := fun u => (u,s)) (NearC.of_contDiff hp t)).diff (by omega)

theorem optical_derivative (hr : RayFamily (J+2) M z z' x p g)
    (hc : WindowC (J+3) M) (ht : t ∈ interiorTime) (hs : s ∈ Window) :
    deriv (fun u ↦ g u s) t * M (x t s) s +
      g t s * pairGrad (velocityRay p g t s) (metricGrad M (x t s) s) = 0 := by
  have hz := K_sub_U (hr.2.2.2.2.1 t (inside ht) s hs).1
  have hf : DifferentiableAt ℝ (familyAt M s) (x t s) :=
    (hc _ hz s hs).space_real.diff (by omega)
  have hx : HasDerivAt (fun u ↦ x u s) (velocityRay p g t s) t :=
    (hr.2.2.2.2.2 t ht s hs).1
  have hg := (hr.2.2.1.time_diff (inside ht) hs).hasDerivAt
  have hd := hg.mul (hf.hasFDerivAt.comp_hasDerivAt t hx)
  rw [spatial_pair] at hd
  have he : (fun _ : ℝ ↦ travel M z z' s) =ᶠ[𝓝 t]
      (fun u ↦ g u s * M (x u s) s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (hr.2.2.2.2.1 u (inside hu) s hs).2.2.symm
  exact (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)

theorem canonical_acceleration (hr : RayFamily (J+2) M z z' x p g)
    (hc : WindowC (J+3) M) (ht : t ∈ interiorTime) (hs : s ∈ Window)
    (hm : 0 < M (x t s) s) (l : Fin 2) :
    HasDerivAt (fun u ↦ velocityRay p g u s l) (acceleration M x p g t s l) t := by
  have hd := optical_derivative hr hc ht hs
  have hp := (hr.2.2.2.2.2 t ht s hs).2 l
  have hg := (hr.2.2.1.time_diff (inside ht) hs).hasDerivAt
  have he : speedSq (velocityRay p g t s) = (g t s)^2 * M (x t s) s := by
    rw [velocity_sq,velocityRay,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      (hr.2.2.2.2.1 t (inside ht) s hs).2.1]
  change HasDerivAt (fun u ↦ g u s * p u s l) _ t
  convert! hg.mul hp using 1
  unfold acceleration numer
  rw [he]
  have hv : velocityRay p g t s l = g t s * p t s l := rfl
  rw [hv]
  change _ * (1/2 * _ * fderiv ℝ (familyAt M s) (x t s) (basisVec l) - _) = _
  rw [← div_eq_inv_mul, div_eq_iff hm.ne']
  linear_combination -p t s l * hd

#print axioms velocity_sq
#print axioms spatial_pair
#print axioms RayC.time_diff
#print axioms optical_derivative
#print axioms canonical_acceleration
end Helmholtz.Concentration.BTwo.Ge
end
