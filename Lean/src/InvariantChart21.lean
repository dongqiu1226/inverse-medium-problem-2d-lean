import BasisChoice21
import CommonDiskAction

/-! A change of measurable inverse, of harmonic frame, or of a Weyl
extension off compact symbols cannot change the concrete calculus. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A B : Op ℂ LocalOp}
set_option maxHeartbeats 2400000

theorem same_packed (ha : UncutPairing A) (hb : UncutPairing B)
    (p q : Transfer ν M a D f) (hp : ∀ n, 0 < scale k n)
    {φ : C(ℂ,ℝ)} {s : Sym} {K : Set PhasePt} (h : Supported M D φ s K) :
    packed A p k φ s = packed B q k φ s := by
  obtain ⟨_,_,_,hc,_,_,h₁,h₂,hz⟩ := h
  funext n
  have c₁ : HasCompactSupport (s n).1 := by
    apply HasCompactSupport.intro hc
    intro x hx
    simpa [valueAt] using congrArg Complex.re (hz n x hx)
  have c₂ : HasCompactSupport (s n).2 := by
    apply HasCompactSupport.intro hc
    intro x hx
    simpa [valueAt] using congrArg Complex.im (hz n x hx)
  unfold packed
  rw [p.equal_lift q,p.equal_read q,OffWindow.compact_action_unique ha hb (hp n) (h₁.1 n) c₁,
    OffWindow.compact_action_unique ha hb (hp n) (h₂.1 n) c₂]

theorem same_representation (ha : UncutPairing A) (hb : UncutPairing B)
    (p q : Transfer ν M a D f) (hp : ∀ n, 0 < scale k n)
    (S : SphereChart (Waves ν)) :
    Represents A p S k = Represents B q S k := by
  funext Q s
  apply propext
  constructor
  · rintro ⟨φ,K,h,hr⟩
    exact ⟨φ,K,h,by rw [← same_packed ha hb p q hp h]; exact hr⟩
  rintro ⟨φ,K,h,hr⟩
  exact ⟨φ,K,h,by rw [same_packed ha hb p q hp h]; exact hr⟩

theorem invariant_calculus (ha : UncutPairing A) (hb : UncutPairing B)
    (p q : Transfer ν M a D f) (hp : ∀ n, 0 < scale k n)
    (orth : DistinctEigenvalues ν) (columns : SurfaceColumns ν) (H G : HarmonicBasis ν) :
    H.chart = G.chart ∧ calculus A p H.chart k = calculus B q G.chart k := by
  have eq := same_harmonic_chart orth columns H G
  refine ⟨eq,?_⟩
  rw [eq]
  unfold calculus Germ
  rw [same_representation ha hb p q hp G.chart]

#print axioms same_packed
#print axioms invariant_calculus
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
