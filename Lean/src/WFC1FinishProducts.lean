import WFC1FinishWhole

/-! Compose a position or kinetic symbol with a smoothing Weyl
operator. The position operator commutes with restriction. The free
operator is evaluated on a global smooth representative. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff SchwartzMap
namespace Helmholtz.Instability.P1HS.Cone.SchwartzDisk
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace

variable {A : Op ℂ DiskOp} {P D : CompOp ℂ DiskOp} {R : Action}
    {t : ℝ} {a : Slice ℂ}

theorem compressed_multiplier (c : PlaneConvention R) (r : Compression R A P D)
    (ht : 0 < t) (ha : Class orderMinusTwo a)
    (v : ℂ → ℝ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    P t (fun p => v p.1) a = pointwise area (positionValue v hv) ∘L realOp A t a := by
  let b : Slice ℂ := fun p => v p.1
  let V := pointwise area (positionValue v hv)
  have hb : Class orderTwo b := order_two (position_jets v hv hc)
  apply ContinuousLinearMap.ext
  refine congrFun (test_dense.equalizer (P t b a).continuous (V.comp (realOp A t a)).continuous ?_)
  funext f
  simp only [Function.comp_apply,comp_apply]
  rw [(r.double t ht a b ha hb f).1,r.single t ht a (order_zero ha)]
  let g := R t a (asTest f)
  change cut (R t b g) = V (cut g)
  apply Lp.ext
  filter_upwards [cut_ae (R t b g),pointwise_ae area (positionValue v hv) (cut g),
    cut_ae g] with x hx hy hz
  rw [hx,show V (cut g) x = _ from hy,hz]
  exact c.position _ ht v hv hc g _

theorem Realization.products (h : Realization A P D) : ProductRules A P D := by
  obtain ⟨S,c,r⟩ := h
  refine ⟨?_,fun _ ht _ ha => compressed_multiplier c r ht ha,
    fun _ ht _ _ ha hb => compressed_dual c r ht ha hb⟩
  intro s hs a ha f
  let g := S s a (asTest f)
  refine ⟨representative g,r.single _ hs _ (order_zero ha) f,?_⟩
  rw [(r.double s hs a kineticSymbol ha kinetic_class f).1]
  filter_upwards [cut_ae (S s kineticSymbol g)] with x hx
  exact hx.trans (c.free s hs g _)

#print axioms Realization.products
end Helmholtz.Instability.P1HS.Cone.SchwartzDisk
end
