import NextA1Realize
import Helmholtz.P1ShortJoin
import HourCStaticZ

/-! Transposition for continuous translation-dominated kernels. Use the
L¹-dense part of L² to justify Fubini. In particular the pointwise bound
used for this interchange is allowed to diverge as h tends to zero. -/
noncomputable section
namespace Helmholtz.StaticConstruction.Kernels
open MeasureTheory Set Filter ContinuousLinearMap
open Helmholtz.Data (Plane)
open Helmholtz.Nontrapping (Signal)
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.LongChain (Op)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (cutoff_l1)
open Helmholtz.P1ShortJoin (compactSignals compact_dense extend_bound)
open scoped ComplexConjugate InnerProduct

variable {h C : ℝ} {T : Op} {d : Plane → Plane → ℂ} {f g : Signal}

def Reads (T : Op) (d : Plane → Plane → ℂ) : Prop :=
  ∀ v : Signal, Integrable (v : Plane → ℂ) → ∀ᵐ x ∂(volume : Measure Plane),
    Integrable (fun y => d x (x-y) * v y) ∧ T v x = ∫ y, d x (x-y) * v y

theorem compact_l1 (hf : f ∈ compactSignals) : Integrable (f : Plane → ℂ) := by
  obtain ⟨R,hr⟩ := hf
  apply cutoff_l1 (isCompact_closedBall (0:Plane) R) f
  filter_upwards [hr] with x hx h
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at h
  exact hx h.le

theorem duality (hf : Integrable (f : Plane → ℂ)) (hg : Integrable (g : Plane → ℂ))
    (hd : Reads T d) (hc : Continuous (Function.uncurry d))
    {D : ℝ} (hb : ∀ x u, ‖d x u‖ ≤ D) :
    inner ℂ (T g) f = ∫ x, (∫ y, conj (d y (y-x)) * f y) * conj (g x) := by
  let B := fun p : Plane × Plane => conj (d p.1 (p.1-p.2)) * f p.1 * conj (g p.2)
  have hc' : Continuous (fun p : Plane × Plane => d p.1 (p.1-p.2)) :=
    hc.comp (continuous_fst.prodMk (continuous_fst.sub continuous_snd))
  have hm : StronglyMeasurable B :=
    ((continuous_star.comp hc').stronglyMeasurable.mul
      ((Lp.stronglyMeasurable f).comp_measurable measurable_fst)).mul
        (continuous_star.comp_stronglyMeasurable
          ((Lp.stronglyMeasurable g).comp_measurable measurable_snd))
  have hi : Integrable B ((volume : Measure Plane).prod volume) := by
    refine ((hf.norm.const_mul D).mul_prod hg.norm).mono' hm.aestronglyMeasurable ?_
    filter_upwards with p
    unfold B
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)) (norm_nonneg _)
  have he : inner ℂ (T g) f = ∫ y, ∫ x, B (y,x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hd g hg] with y hy
    change f y * conj (T g y) = _
    rw [hy.2,← integral_conj,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [B,map_mul]
    ring
  rw [he,integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [B]
  rw [← integral_mul_const]

structure Controlled (E : Envelope h C) (d : Plane → Plane → ℂ) : Prop where
  cont : Continuous (Function.uncurry d)
  bound : ∀ x u, ‖d x u‖ ≤ E.p u
  vary : ∀ x y u, ‖d y u - d x u‖ ≤ ‖x-y‖ * E.p u

variable {E : Envelope h C}

theorem Controlled.opNorm (D : Controlled E d) (hc : 0 < C) (hd : Reads T d) : ‖T‖ ≤ C := by
  refine extend_bound T hc.le ?_
  intro v hv
  exact difference_schur (fun x y => d x (x-y))
    (D.cont.comp (continuous_fst.prodMk (continuous_fst.sub continuous_snd)))
    E.p E.finite (fun x y => D.bound _ _) hc E.mass v _
    ((hd v (compact_l1 hv)).mono fun _ h => h.2)

theorem Controlled.transpose (D : Controlled E d) (hc : 0 < C) (hd : Reads T d)
    (hs : ∀ x y, conj (d y (y-x)) = d y (x-y))
    (hf : Integrable (f : Plane → ℂ)) :
    ∀ᵐ x ∂(volume : Measure Plane),
      Integrable (fun y => d y (x-y) * f y) ∧ adjoint T f x = ∫ y, d y (x-y) * f y := by
  let K := fun x y => d y (x-y)
  have hk : Continuous (Function.uncurry K) :=
    D.cont.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))
  have hp : ∀ x y, ‖K x y‖ ≤ E.p (x-y) := fun x y => D.bound _ _
  obtain ⟨z,hz,_⟩ := Early.vector E hc hk hp f
  have hpair (g : Signal) (hg : g ∈ compactSignals) : inner ℂ g (adjoint T f) = inner ℂ g z := by
    rw [adjoint_inner_right,duality hf (compact_l1 hg) hd D.cont
      (fun x u => (D.bound x u).trans (E.ceiling u)),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    change _ = z x * conj (g x)
    simp only [hs,hx,K]
  have hall : ∀ g : Signal, inner ℂ g (adjoint T f) = inner ℂ g z := by
    intro g
    exact closure_minimal (show compactSignals ⊆
      {g | inner ℂ g (adjoint T f) = inner ℂ g z} from fun v hv => hpair v hv)
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) (compact_dense g)
  have he : adjoint T f = z := ext_inner_left ℂ hall
  rw [he]
  exact hz.mono fun x hx => ⟨Early.row_input E hk hp f x,hx⟩

theorem Controlled.skew (D : Controlled E d) (hh : 0 < h) (hc : 0 < C)
    (hd : Reads T d) (hs : ∀ x y, conj (d y (y-x)) = d y (x-y)) :
    ‖adjoint T - T‖ ≤ C*h := by
  let K := fun x y => d y (x-y) - d x (x-y)
  have hk : Continuous (Function.uncurry K) :=
    (D.cont.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))).sub
      (D.cont.comp (continuous_fst.prodMk (continuous_fst.sub continuous_snd)))
  refine extend_bound _ (by positivity) ?_
  intro v hv
  have hi := compact_l1 hv
  refine difference_schur K hk E.q E.finite'
    (fun x y => (D.vary x y (x-y)).trans (E.first _)) (by positivity) E.mass' v _ ?_
  filter_upwards [D.transpose hc hd hs hi,hd v hi,Lp.coeFn_sub (adjoint T v) (T v)]
    with x hu hw hz
  rw [sub_apply,hz,Pi.sub_apply,hu.2,hw.2,← integral_sub hu.1 hw.1]
  exact integral_congr_ae (Eventually.of_forall fun _ => (sub_mul _ _ _).symm)

end Helmholtz.StaticConstruction.Kernels
end
