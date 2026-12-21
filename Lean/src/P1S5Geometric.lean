import P1S5DualKernel
import P1S5InteriorNormal
import P1S5Nullspace

/-!
Class C. Lemma 5.5, source/main.tex 1635–1678.
Use the same optical data for the compact estimate on the disk
and the distributional regularity on the larger test disk.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness Helmholtz.P1S5Gain
open Helmholtz.P1S5Kernel Helmholtz.P1S5Polar MeasureTheory Set
set_option maxHeartbeats 1500000

variable {n : Medium} {r b s c B : ℝ} {u : Rays} {τ : ExitTimes}
    {J : Medium → Contrast → InData b}

def Geometry (n : Medium) (r b : ℝ) (u : Rays) (τ : ExitTimes) (s c B : ℝ) : Prop :=
  ∃ (Q : Entry) (P : Center) (j : Kernel) (T : ℝ),
    PullbackNull b Q ∧ Through n τ Q P ∧ Santalo n b u τ Q ∧
    InteriorPolar r n u τ Q P j ∧ Measurable (Function.uncurry j) ∧
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y → j x y = j y x) ∧
    (∀ᵐ x ∂area, ∀ᵐ θ ∂circle, τ n (Q x θ) ≤ T) ∧ InteriorExpansion n j r s c B

theorem Geometry.restrict (hg : Geometry n r b u τ s c B) (hr : 1 < r) :
    ExpandedData n b u τ s c B := by
  obtain ⟨Q,P,j,T,hq,hp,ha,hl,hm,hy,ht,he⟩ := hg
  exact ⟨Q,P,j,T,hq,hp,ha,hl.restrict hr,hm,hy,ht,he.restrict hr hy⟩

theorem geometric_regularity {S : Set Medium} (hn : n ∈ S) (hd : ContDiff ℝ 4 n.n)
    (hr : 1 < r) (hs : r < s) (hc : 0 < c) (hrep : RayRepresentation S b u τ J)
    (ht : TestRays r n b u τ J) (hg : Geometry n r b u τ s c B)
    (N : Test r → State)
    (hpair : ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N i) = inner ℝ (J n v) (J n i.val))
    {z : State} (hz : z ∈ Limits) (h : ∀ i, inner ℝ z (N i) = 0) :
    ∃ v : Contrast, Supported v ∧ down v = z ∧ InHOne v := by
  obtain ⟨Q,P,j,T,hq,hp,ha,hl,hm,hy,hT,hE⟩ := hg
  obtain ⟨C,A,hA,he,hj⟩ := dual_kernel hd hr hs hc hE
  refine normal_regularity hd hr hA he ?_ hz h
  intro v w U hv hw hu i g H hg hh
  obtain ⟨hi,hv'⟩ := weighted_pair hr hA hj hv hw hu i hg hh
  exact (hpair v hv i).trans ((interior_normal hn hrep ht hq hp ha hl hm hv i hi).trans hv')

#print axioms Geometry.restrict
#print axioms geometric_regularity
end Helmholtz.Interfaces.RayForms
end
