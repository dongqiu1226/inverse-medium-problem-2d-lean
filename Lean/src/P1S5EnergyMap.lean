import P1S5SpatialTransport
import P1S5PolyGrad

/-!
Class C. Lemma 5.9, source/main.tex 3030–3056, 3102–3112.
Energy invariance for the actual forward and backward flows and
all of their finite compositions. Both conjugated generators have
the required intercept derivative since the intercept is real.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

def EnergyMap (F : Family) :=
  MapsSpatial F ∧ Preserves F ∧
    ∀ ⦃z : Plane⦄ ⦃a : GenField⦄ ⦃x : JetField⦄ ⦃D m : ℕ⦄,
      GReg z a D → InterceptLaw z a D → JReg z x D → m ≤ D → FlatC x z m →
      ∀ n ≤ m, ∀ t, traceC (act F a x) z t n = traceC x z t n

variable {z : Plane} {F G : Family} {a : GenField} {x : JetField} {D m : ℕ}

theorem GReg.bar (ha : GReg z a D) :
    GReg z (fun u t => barData (a u t)) D := by
  refine ⟨ha.1.bar,?_⟩
  filter_upwards [ha.2] with u h
  exact h.bar

theorem InterceptLaw.bar (hi : InterceptLaw z a D) (ha : SData z a D) :
    InterceptLaw z (fun u t => barData (a u t)) D := by
  intro k hk v t
  have h := ((ha k 0 (by omega)).atPoint t).hasFDerivAt.star
  have he : Dx z v (scalarC (fun u t => barData (a u t)) k) t =
      conj (Dx z v (scalarC a k) t) := by
    change fderiv ℝ (fun u => star (a u t k 0)) z v = _
    rw [h.fderiv]
    rfl
  rw [he,hi k hk,map_mul,Complex.conj_ofReal]
  rfl

theorem EnergyMap.reg (hf : EnergyMap F) (ha : GReg z a D) (hx : JReg z x D) :
    JReg z (act F a x) D := by
  refine ⟨hf.1 ha.1 hx.1,?_⟩
  filter_upwards [ha.2,hx.2] with u hu hv
  exact hf.2.1 hu hv

theorem EnergyMap.flat (hf : EnergyMap F) (ha : GReg z a D) (hi : InterceptLaw z a D)
    (hx : JReg z x D) (hm : m ≤ D) (hl : FlatC x z m) :
    FlatC (act F a x) z m := by
  intro n hn t
  have he := hf.2.2 ha hi hx hm hl n hn.le
  exact (he t).trans ((hl n hn t).trans (he 0).symm)

theorem EnergyMap.comp (hf : EnergyMap F) (hg : EnergyMap G) :
    EnergyMap (fun a x => F a (G a x)) := by
  refine ⟨hf.1.comp hg.1,hf.2.1.comp hg.2.1,?_⟩
  intro z a x D m ha hi hx hm hl n hn t
  exact (hf.2.2 ha hi (hg.reg ha hx) hm (hg.flat ha hi hx hm hl) n hn t).trans
    (hg.2.2 ha hi hx hm hl n hn t)

theorem EnergyMap.bar (hf : EnergyMap F) : EnergyMap (fun a => F (barData a)) := by
  refine ⟨hf.1.bar,hf.2.1.bar,?_⟩
  intro z a x D m ha hi hx hm hl
  exact hf.2.2 ha.bar (hi.bar ha.1) hx hm hl

theorem action_energy : EnergyMap (fun a => action a) := by
  refine ⟨action_spatial,action_preserves,?_⟩
  intro z a x D m ha hi hx hm hl n hn t
  exact trace_invariant ha hi hx hm hl hn 1 t

theorem inverse_energy : EnergyMap (fun a => (action a).symm) := by
  refine ⟨inverse_spatial,inverse_preserves,?_⟩
  intro z a x D m ha hi hx hm hl n hn t
  exact trace_invariant ha hi hx hm hl hn (-1) t

theorem EnergyMap.iter (hf : EnergyMap F) (r : ℕ) :
    EnergyMap (fun a => (F a)^[r]) := by
  induction r with
  | zero =>
    constructor
    · intro z D a x ha hx
      exact hx
    constructor
    · intro D a x ha hx
      exact hx
    intro z a x D m ha hi hx hm hl n hn t
    rfl
  | succ r ih =>
    have he : (fun a => (F a)^[r+1]) =
        fun a x => F a ((F a)^[r] x) := by
      funext a x
      exact Function.iterate_succ_apply' _ _ _
    rw [he]
    exact hf.comp ih

#print axioms GReg.bar
#print axioms InterceptLaw.bar
#print axioms EnergyMap.reg
#print axioms EnergyMap.flat
#print axioms EnergyMap.comp
#print axioms EnergyMap.bar
#print axioms action_energy
#print axioms inverse_energy
#print axioms EnergyMap.iter
end Helmholtz.P1S5Flow
end
