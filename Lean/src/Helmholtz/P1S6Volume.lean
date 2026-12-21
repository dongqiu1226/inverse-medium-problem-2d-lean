import Helmholtz.OriginalInstability
import Helmholtz.P1HSIdeal

/-! Section 6, lines 2281–2295 and 2490–2508, C. Local differentiation
of the volume equation via one bounded left inverse at the base point. -/
noncomputable section
open ContinuousLinearMap Set Filter
open scoped Topology
namespace Helmholtz.Instability.P1HS

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (F M Q : V →L[ℝ] V) (I : V) {v : ℝ → V} {b : ℝ} {U : Set ℝ}

theorem volume_step (h : ∀ t ∈ U, v t = I + F ((M+t • Q) (v t)))
    (hb : b ∈ U) {t : ℝ} (ht : t ∈ U) :
    v t - v b - F ((M+b • Q) (v t - v b)) = (t-b) • F (Q (v t)) := by
  have hh : v t-v b = F ((M+t • Q) (v t)) - F ((M+b • Q) (v b)) := by
    exact (congrArg₂ (fun x y : V => x-y) (h t ht) (h b hb)).trans (add_sub_add_left_eq_sub _ _ _)
  calc
    _ = (F ((M+t • Q) (v t)) - F ((M+b • Q) (v b))) -
        F ((M+b • Q) (v t - v b)) := congrArg (fun w => w - F ((M+b • Q) (v t-v b))) hh
    _ = _ := by
      simp only [map_sub,add_apply,smul_apply,
        map_add,map_smul,sub_smul]
      abel

theorem volume_deriv (T : V →L[ℝ] V) (hU : IsOpen U) (hb : b ∈ U)
    (h : ∀ t ∈ U, v t = I + F ((M+t • Q) (v t)))
    (ht : ∀ y, T (y-F ((M+b • Q) y)) = y) :
    HasDerivAt v (T (F (Q (v b)))) b := by
  let R := T.comp (F.comp Q)
  apply Original.local_slope v b R R.continuous (norm_nonneg R) R.le_opNorm
  filter_upwards [hU.mem_nhds hb] with t h₁
  have hi := congrArg T (volume_step F M Q I h hb h₁)
  rw [ht,map_smul] at hi
  exact hi

section Hilbert
variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  (a : HilbertBasis ι ℂ X)
  (left : (Y →L[ℂ] Y) →L[ℝ] Columns ι Y →L[ℝ] Columns ι Y)
  (hl : ∀ A v, includeHS a (left A v) = A ∘L includeHS a v)

include hl in
theorem inverse_lift {T G R : Y →L[ℂ] Y} (h : ∀ y, T (y-G (R y)) = y)
    (w : Columns ι Y) : left T (w - left G (left R w)) = w := by
  apply faithful a
  rw [hl,map_sub,hl,hl]
  apply ContinuousLinearMap.ext
  intro x
  exact h _

include hl in
theorem volume_lift {G M Q : Y →L[ℂ] Y} {J u : Columns ι Y} {t : ℝ}
    (h : ∀ g, includeHS a u g = includeHS a J g + G ((M+t • Q) (includeHS a u g))) :
    u = J + left G ((left M + t • left Q) u) := by
  apply faithful a
  rw [map_add,hl,← map_smul,← map_add,hl]
  apply ContinuousLinearMap.ext
  intro x
  exact h x
end Hilbert

#print axioms inverse_lift
#print axioms volume_lift
#print axioms volume_step
#print axioms volume_deriv
end Helmholtz.Instability.P1HS
