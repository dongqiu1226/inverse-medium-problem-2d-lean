import NextB1Sector
import NextB2Identity

/-! Produce the classical scalar Jacobi IVP from the Volterra inverse,
including derivatives at the two interval endpoints. Extending the source
before integrating avoids differentiating a clamped solution at a corner. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Jacobi
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.WFB1.Jacobi (Path FieldAt field_flip solve solve_integral kern_interval
  system_unit_all coeff coeff_area)
open scoped Topology Real ContDiff unitInterval

set_option maxHeartbeats 2200000

def clip : ℝ → I := projIcc 0 1 zero_le_one
theorem clip_cont : Continuous clip := continuous_projIcc
theorem clip_same (u : I) : clip (u:ℝ) = u :=
  projIcc_of_mem _ u.property

def source (F : Path) (u : ℝ) := F (clip u) * solve F (clip u)
def slope (F : Path) (u : ℝ) := 1 - ∫ s in (0:ℝ)..u, source F s
def base (F : Path) (u : ℝ) := u * slope F u + ∫ s in (0:ℝ)..u, s * source F s

theorem source_cont (F : Path) : Continuous (source F) :=
  (F.continuous.comp clip_cont).mul ((solve F).continuous.comp clip_cont)

theorem primitive_deriv {g : ℝ → ℝ} (h : Continuous g) (u : ℝ) :
    HasDerivAt (fun x => ∫ s in (0:ℝ)..x, g s) (g u) u :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem slope_deriv (F : Path) (u : ℝ) :
    HasDerivAt (slope F) (-(source F u)) u :=
  (primitive_deriv (source_cont F) u).const_sub 1

theorem base_deriv (F : Path) (u : ℝ) :
    HasDerivAt (base F) (slope F u) u := by
  have hi : Continuous (fun t => t * source F t) := continuous_id.mul (source_cont F)
  convert! ((hasDerivAt_id' u).mul (slope_deriv F u)).add (primitive_deriv hi u) using 1
  ring

theorem base_value (F : Path) (u : I) : base F u = solve F u := by
  have hk := kern_interval u (source F)
  simp only [source,clip_same] at hk
  have h₁ := (source_cont F).const_mul (u:ℝ)
  have h₂ : Continuous (fun t => t * source F t) := continuous_id.mul (source_cont F)
  have he : (∫ s in (0:ℝ)..(u:ℝ), ((u:ℝ)-s)*source F s) =
      (u:ℝ)*(∫ s in (0:ℝ)..(u:ℝ), source F s) -
        ∫ s in (0:ℝ)..(u:ℝ), s*source F s := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  rw [solve_integral (system_unit_all F) u,hk]
  change base F u = (u:ℝ) - ∫ s in (0:ℝ)..(u:ℝ), ((u:ℝ)-s)*source F s
  rw [he,base,slope]
  ring

theorem second (F : Path) {u : ℝ} (hu : u ∈ I) :
    HasDerivAt (slope F) (-(F (clip u)*base F u)) u := by
  have he : base F u = solve F (clip u) := by
    rw [show clip u = ⟨u,hu⟩ from projIcc_of_mem _ hu]
    exact base_value F ⟨u, hu⟩
  rw [he]
  exact slope_deriv F u

def value (d : ℝ) (K : Path) := d * solve ((d*d) • K) 1

theorem field {d : ℝ} (hd : 0 < d) (K : Path) : FieldAt d K (value d K) := by
  let F : Path := (d*d) • K
  let k := fun s => K (clip (s/d))
  let j := fun s => d * base F (s/d)
  let p := fun s => slope F (s/d)
  have hi (s : ℝ) : HasDerivAt (fun t => t/d) (1/d) s :=
    (hasDerivAt_id' s).div_const d
  refine ⟨hd,k,j,p,(K.continuous.comp (clip_cont.comp (continuous_id.div_const d))).continuousOn,
    ?_,?_,?_,?_,?_,?_⟩
  · intro t
    rw [show k (d*(t:ℝ)) = K (clip (d*(t:ℝ)/d)) from rfl,mul_comm d,
      mul_div_cancel_right₀ _ hd.ne',clip_same]
  · intro s _
    convert! ((base_deriv F (s/d)).comp s (hi s)).const_mul d using 1
    unfold p
    field_simp
  · intro s hs
    have hm : s/d ∈ I := ⟨div_nonneg hs.1 hd.le,(div_le_one hd).mpr hs.2⟩
    convert! (second F hm).comp s (hi s) using 1
    simp only [F,j,k,ContinuousMap.smul_apply,smul_eq_mul]
    field_simp
    <;> ring
  · simp [j,base]
  · simp [p,slope]
  · unfold value j
    rw [div_self hd.ne']
    exact congrArg (d*·) (base_value F 1)

theorem symmetry {d e : ℝ} (hd : 0 < d) (he : d = e) {K R : Path}
    (hr : ∀ t : I, R (unitInterval.symm t) = K t) : value d K = value e R := by
  subst e
  exact field_flip (field hd K) (field hd R) hr

#print axioms field
#print axioms symmetry
end Helmholtz.Simple.Upper.Incoming.Boundary.Jacobi
end
