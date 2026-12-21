import Helmholtz.P1S6Rescaling
import Helmholtz.P1S6HankelKernel
import Helmholtz.P1S6WeakAction

/-! Lemma 6.3, lines 2513–2555. Class C. Free Green identity on the actual measurement disk from the unit fundamental solution. Kernel transposition proves the incoming identity on the same test class. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow TestSpace
variable {t : ℝ} {B : ℂ → ℂ} {F : Waves area →L[ℂ] Waves area}

theorem radial_test (hb : Fundamental B) (ht : 0 < t) (x : Disk) (f : CompactTest) :
    (∫ y, radial coordinates t B x y * kineticDisk t f y ∂area) = f.val (coordinates x) := by
  let g := fun y : ℂ => ((t^2:ℝ)⁻¹ • B ((‖coordinates x-y‖:ℂ)/(t:ℂ))) * kinetic t f.val y
  have hz : ∀ y ∉ Metric.closedBall (0:ℂ) 4, g y = 0 := by
    intro y hy
    unfold g
    rw [kinetic_zero t f (by simpa [Metric.mem_closedBall] using hy),mul_zero]
  change (∫ y, g (coordinates y) ∂area) = _
  rw [← coord_embed.measurableEmbedding.integral_map g,coord_area,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact fundamental_scaled (coordinates x) f hb ht

theorem radial_transpose (hb : Fundamental B) (ht : 0 < t) (x : Disk) (f : CompactTest) :
    (∫ y, conj (radial coordinates t B y x) * kineticDisk t f y ∂area) = f.val (coordinates x) := by
  have he := congrArg conj (radial_test hb ht x (conjugated f))
  rw [← integral_conj] at he
  have hz : conj ((conjugated f).val (coordinates x)) = f.val (coordinates x) :=
    starRingEnd_self_apply _
  rw [hz] at he
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) he
  have hs : radial coordinates t B y x = radial coordinates t B x y := by
    unfold radial scaledFree Hankel.free
    rw [norm_sub_rev]
  have hc : kineticDisk t (conjugated f) y = conj (kineticDisk t f y) :=
    kinetic_conj t f (coordinates y)
  dsimp only
  rw [hs,map_mul,hc,starRingEnd_self_apply]

theorem disk_inverse (hb : Fundamental B) (ht : 0 < t)
    (hi : Integrable (Function.uncurry (radial coordinates t B)) (area.prod area))
    (hf : Represents area F (radial coordinates t B)) :
    Inverse insertTest (freeDifferential t) F := by
  intro f
  constructor
  · apply Lp.ext
    filter_upwards [hf (kineticDisk t f),embed_ae area (f.val.comp coordinates)] with x hx hy
    exact (hx.trans (radial_test hb ht x f)).trans hy.symm
  apply ext_inner_left ℂ
  refine congrFun (disk_dense.equalizer
    (g:=fun v => inner ℂ v ((F†) (freeDifferential t f)))
    (h:=fun v => inner ℂ v (insertTest f)) (by fun_prop) (by fun_prop) ?_)
  funext g
  simp only [Function.comp_apply,adjoint_inner_right,freeDifferential]
  rw [kernel_transpose hi hf,insertTest,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_ae area g,embed_ae area (f.val.comp coordinates)] with x hx hy
  rw [integral_const_mul,radial_transpose hb ht,hx,hy,RCLike.inner_apply]
  exact mul_comm _ _

#print axioms radial_test
#print axioms radial_transpose
#print axioms disk_inverse
end Helmholtz.Instability.P1HS

