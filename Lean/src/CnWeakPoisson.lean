import CnFreeGraph

/-!
Lemmas 3.1 and 3.2. The only elliptic input is the constant-coefficient
interior estimate on concentric disks, for arbitrary L² input pairs.
The uniqueness input is the fundamental lemma for compactly supported
smooth tests against a locally integrable function. Neither mentions
families of solutions or a complex parameter.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.WaveWindow.FirstWave.PlanarTests (mult mult_ae mult_bound multField)


def PoissonInteriorL2 : Prop :=
  ∀ r R : ℝ, 0 < r → r < R → ∃ A : ℝ, 0 < A ∧
    ∀ u v : Space, InGraph R u v → WeakTwo r u (A*(‖u‖+‖v‖))

def DistributionUnique : Prop :=
  ∀ r : ℝ, 0 < r → ∀ v : Space,
    (∀ φ, Here r φ → (∫ x, v x * φ x) = 0) → SameDisk r v 0

variable {r R : ℝ} {u v w : Space} {i : Fin 2}

theorem InGraph.change {f g f' g' : Field} (h : InGraph R f g)
    (hf : SameDisk R f f') (hg : SameDisk R g g') : InGraph R f' g' := by
  intro φ hφ
  apply (h φ hφ).change
  filter_upwards [hf,hg] with x hx hy
  rcases lt_or_ge ‖x‖ R with hh|hh
  · rw [hx hh,hy hh]
  · obtain ⟨ha,hb⟩ := vanishing_test hφ hh
    simp [ha,hb]

theorem PoissonInteriorL2.continuous_data (h : PoissonInteriorL2) : PoissonInterior := by
  intro r R hr hR
  obtain ⟨A,hA,ha⟩ := h _ _ hr hR
  refine ⟨A,hA,?_⟩
  intro u f hu hf he
  have hh : InGraph R u f := he
  have hu' := onBall_same R hu
  have hf' := onBall_same R hf
  have hw := ha _ _ (hh.change hu' hf')
  rw [disk_extension R hu,disk_extension R hf]
  exact hw.continuous_rep hu (hu'.symm.shrink hR.le)

theorem DistributionUnique.equal (h : DistributionUnique) (hr : 0 < r)
    (hu : trim r u = u) (hv : trim r v = v)
    (he : ∀ φ, ∀ hφ : Here r φ, hφ.test.action u = hφ.test.action v) : u = v := by
  have hh : SameDisk r (⇑(u-v : Space)) 0 := by
    apply h r hr
    intro φ hφ
    rw [← hφ.test.eval,map_sub,he _ hφ,sub_self]
  have hz : SameDisk r u v := by
    filter_upwards [hh,Lp.coeFn_sub u v] with x hx hy hx'
    have ha := hx hx'
    rw [hy,Pi.sub_apply,Pi.zero_apply] at ha
    exact sub_eq_zero.mp ha
  exact hu.symm.trans ((trim_eq_iff.mpr hz).trans hv)

theorem WeakPartial.unique (h : WeakPartial r i u v) (g : WeakPartial r i u w)
    (hd : DistributionUnique) (hr : 0 < r) (hv : trim r v = v) (hw : trim r w = w) :
    v = w := by
  apply hd.equal hr hv hw
  intro φ hφ
  exact add_left_cancel ((partial_iff.mp h _ hφ).trans (partial_iff.mp g _ hφ).symm)

theorem WeakPartial.add {u' v' : Space} (h : WeakPartial r i u v)
    (g : WeakPartial r i u' v') :
    WeakPartial r i (u+u' : Space) (v+v' : Space) := by
  apply partial_iff.mpr
  intro φ hφ
  rw [map_add,map_add,add_add_add_comm,partial_iff.mp h _ hφ,
    partial_iff.mp g _ hφ,add_zero]

theorem WeakPartial.scale (h : WeakPartial r i u v) (a : ℂ) :
    WeakPartial r i (a • u : Space) (a • v : Space) := by
  apply partial_iff.mpr
  intro φ hφ
  rw [map_smul,map_smul,← smul_add,partial_iff.mp h _ hφ,smul_zero]

#print axioms InGraph.change
#print axioms PoissonInteriorL2.continuous_data
#print axioms DistributionUnique.equal
#print axioms WeakPartial.unique
#print axioms WeakPartial.add
#print axioms WeakPartial.scale

end Helmholtz.Direct.Comparison
end
