import FinishB2Labels

/-! Scalar inversion in the boundary slot. Use the projection on the
actual angular column. No global choice of tangent angle is required. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Plane)
open Helmholtz.Simple.Upper.Incoming.Boundary (Face)
open Helmholtz.P1S5Kernel (direction)
open Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3000000

def col (F : Face → Plane) (q : Face) (w : Face) := fderiv ℝ F q w
def up : Face := (0,1)
def across (j : Fin 2) : Face := (direction j,0)
def slopeAt (F : Face → Plane) (q : Face) (j : Fin 2) :=
  -inner ℝ (col F q up) (col F q (across j)) / ‖col F q up‖^2

variable {F : Face → Plane} {p : Face} {j : Fin 2} {x : Plane} {u : ℝ → ℝ}

def selector (F : Face → Plane) (p : Face) (q : Face) : Face :=
  (q.1,inner ℝ (col F p up) (F q))

theorem selector_inverse (hc : ContDiffAt ℝ 4 F p) (hd : col F p up ≠ 0) :
    ∃ Q : Face → Face, ContDiffAt ℝ 4 Q (selector F p p) ∧
      ∀ᶠ q in 𝓝 p, Q (selector F p q) = q := by
  let G := selector F p
  let P := ContinuousLinearMap.fst ℝ Plane ℝ
  let T := (innerSL ℝ (col F p up)).comp (fderiv ℝ F p)
  let A := P.prod T
  have hg : ContDiffAt ℝ 4 G p :=
    P.contDiff.contDiffAt.prodMk ((innerSL ℝ (col F p up)).contDiff.contDiffAt.comp p hc)
  have ha : HasFDerivAt G A p :=
    P.hasFDerivAt.prodMk ((innerSL ℝ (col F p up)).hasFDerivAt.comp p
      (hc.differentiableAt (by norm_num)).hasFDerivAt)
  have hz : ∀ r, A r = 0 → r = 0 := by
    intro r hr
    have hx : r.1 = 0 := congrArg Prod.fst hr
    have hy : T r = 0 := congrArg Prod.snd hr
    have he : r = r.2 • up := by ext <;> simp [up,hx]
    conv_lhs at hy => rw [he,map_smul]
    change r.2 * inner ℝ (col F p up) (col F p up) = 0 at hy
    rw [real_inner_self_eq_norm_sq] at hy
    exact Prod.ext hx ((mul_eq_zero.mp hy).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)))
  have hi : Function.Injective A := by
    intro a b hab
    exact sub_eq_zero.mp (hz _ (by rw [map_sub,hab,sub_self]))
  have hsur : Function.Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  let L := (LinearEquiv.ofBijective A.toLinearMap ⟨hi,hsur⟩).toContinuousLinearEquiv
  have he : HasFDerivAt G (L : Face →L[ℝ] Face) p := ha
  have hh : HasStrictFDerivAt G (L : Face →L[ℝ] Face) p := hg.hasStrictFDerivAt' he (by norm_num)
  exact ⟨hh.localInverse G L p,hg.to_localInverse he (by norm_num),hh.eventually_left_inverse⟩

theorem line_zero (j : Fin 2) (x : Plane) : HalfOrder.line j x 0 = x := by
  simp [HalfOrder.line]

theorem line_speed (j : Fin 2) (x : Plane) :
    HasDerivAt (HalfOrder.line j x) (direction j) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (direction j)).const_add x

theorem implicit_derivative (hc : ContDiffAt ℝ 4 F (x,u 0)) (hd : col F (x,u 0) up ≠ 0)
    (hu : ContinuousAt u 0)
    (he : (fun t => F (HalfOrder.line j x t,u t)) =ᶠ[𝓝 0] fun _ => F (x,u 0)) :
    HasDerivAt u (slopeAt F (x,u 0) j) 0 := by
  let p : Face := (x,u 0)
  let v := fun t => (HalfOrder.line j x t,u t)
  have hp : v 0 = p := Prod.ext (line_zero _ _) rfl
  have hv : Tendsto v (𝓝 0) (𝓝 p) := by
    rw [← hp]
    exact (line_speed j x).continuousAt.tendsto.prodMk_nhds hu.tendsto
  let c := inner ℝ (col F p up) (F p)
  let y := fun t => (HalfOrder.line j x t,c)
  obtain ⟨Q,hQ,hleft⟩ := selector_inverse hc hd
  have h₁ : v =ᶠ[𝓝 0] Q ∘ y := by
    filter_upwards [hv.eventually hleft,he] with t ht ht'
    have h' : selector F p (v t) = y t := Prod.ext rfl
      (congrArg (fun z => inner ℝ (col F p up) z) ht')
    exact ht.symm.trans (congrArg Q h')
  have h₂ : y 0 = selector F p p := Prod.ext (line_zero _ _) rfl
  rw [← h₂] at hQ
  have hdv : DifferentiableAt ℝ v 0 :=
    ((hQ.differentiableAt (by norm_num)).comp 0
      ((line_speed j x).differentiableAt.prodMk (hasDerivAt_const (0:ℝ) c).differentiableAt)).congr_of_eventuallyEq h₁
  have hdu : HasDerivAt u (deriv u 0) 0 := hdv.snd.hasDerivAt
  have h₃ : HasDerivAt v (direction j,deriv u 0) 0 := (line_speed j x).prodMk hdu
  have hv₁ : DifferentiableAt ℝ F (v 0) := by rw [hp]; exact hc.differentiableAt (by norm_num)
  have hf := hv₁.hasFDerivAt.comp_hasDerivAt 0 h₃
  have hz : fderiv ℝ F p (direction j,deriv u 0) = 0 := by
    rw [← hp]
    exact hf.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  rw [show (direction j,deriv u 0) = across j + deriv u 0 • up by
    ext <;> simp [across,up],map_add,map_smul] at hz
  have hr := congrArg (fun z => inner ℝ (col F p up) z) hz
  change inner ℝ (col F p up) (col F p (across j) + deriv u 0 • col F p up) =
    inner ℝ (col F p up) 0 at hr
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,inner_zero_right] at hr
  have h : deriv u 0 = slopeAt F p j := by
    rw [slopeAt,eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))]
    linarith
  rwa [h] at hdu
end Helmholtz.Simple.Upper.HalfOrder.Variation
end
