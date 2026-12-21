import GeWKBTransfer
import HelmholtzDifference

/-!
Lemma 5.2, lines 1518–1527. Classification A/C.
The same Cartesian second derivative is used for the source,
resolvent and optical remainder. The sign is −Δ−k²n.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

abbrev complexLaplace := LocalResolvent.lap

def negativeHelmholtz (n : ScalarField) (k : ℝ) (f : Plane → ℂ) (x : Plane) :=
  -complexLaplace f x - (k:ℂ)^2*(n x:ℂ)*f x

def ansatz (φ a c : ScalarField) (k : ℝ) (x : Plane) :=
  PhaseLift.Single.wkb k (φ x) (a x) (c x)

def lineAxis (x : Plane) (i : Fin 2) (t : ℝ) := x+t • basisVec i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dirOne (f : Plane → E) (x : Plane) (i : Fin 2) := fderiv ℝ f x (basisVec i)
def dirTwo (f : Plane → E) (x : Plane) (i : Fin 2) :=
  fderiv ℝ (fderiv ℝ f) x (basisVec i) (basisVec i)

def LocalC (f : Plane → E) (x : Plane) :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y

def JetAtZero (f : ℝ → E) (u v : E) :=
  (∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t) ∧
  HasDerivAt f u 0 ∧ HasDerivAt (deriv f) v 0

variable {f : Plane → E} {x : Plane} {i : Fin 2}

theorem LocalC.here (h : LocalC f x) : ContDiffAt ℝ 2 f x :=
  Filter.Eventually.self_of_nhds h

theorem LocalC.diff (h : LocalC f x) : DifferentiableAt ℝ f x :=
  h.here.differentiableAt (by norm_num)

theorem LocalC.second (h : LocalC f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (show ContDiffAt ℝ 1 (fderiv ℝ f) x from
    h.here.fderiv_right (by norm_num)).differentiableAt one_ne_zero

theorem lineAxis_diff (x : Plane) (i : Fin 2) (t : ℝ) :
    HasDerivAt (lineAxis x i) (basisVec i) t := by
  simpa only [lineAxis,one_smul] using!
    ((hasDerivAt_id' t).smul_const (basisVec i)).const_add x

theorem lineAxis_zero (x : Plane) (i : Fin 2) : lineAxis x i 0 = x := by
  simp [lineAxis]

theorem LocalC.axis_jet (h : LocalC f x) (i : Fin 2) :
    JetAtZero (f ∘ lineAxis x i) (dirOne f x i) (dirTwo f x i) := by
  have hh : Tendsto (lineAxis x i) (𝓝 0) (𝓝 x) := by
    simpa only [lineAxis_zero] using (lineAxis_diff x i 0).continuousAt.tendsto
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (f ∘ lineAxis x i)
      (dirOne f (lineAxis x i t) i) t := by
    filter_upwards [hh.eventually h] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (lineAxis_diff x i t)
  have he : deriv (f ∘ lineAxis x i) =ᶠ[𝓝 0] fun t ↦ dirOne f (lineAxis x i t) i :=
    hd.mono (fun _ ht ↦ ht.deriv)
  have hv : HasFDerivAt (fun _ : Plane ↦ basisVec i) (0 : Plane →L[ℝ] Plane) x :=
    hasFDerivAt_const _ _
  have hw := h.second.hasFDerivAt.clm_apply hv
  have hu : HasDerivAt (lineAxis x i) (basisVec i) 0 := lineAxis_diff _ _ _
  have h₁ := hd.self_of_nhds
  rw [lineAxis_zero] at h₁
  refine ⟨hd.mono (fun _ ht ↦ ht.differentiableAt),h₁,?_⟩
  have hw' : HasFDerivAt (fun y ↦ dirOne f y i)
      (fderiv ℝ (fun y ↦ dirOne f y i) x) (lineAxis x i 0) := by
    rw [lineAxis_zero]
    exact hw.differentiableAt.hasFDerivAt
  have hk := hw'.comp_hasDerivAt 0 hu
  have hm : fderiv ℝ (fun y ↦ dirOne f y i) x (basisVec i) = dirTwo f x i := by
    unfold dirOne dirTwo
    rw [hw.fderiv]
    simp
  rw [hm] at hk
  exact hk.congr_of_eventuallyEq he

#print axioms LocalC.here
#print axioms LocalC.diff
#print axioms LocalC.second
#print axioms lineAxis_diff
#print axioms lineAxis_zero
#print axioms LocalC.axis_jet
end Helmholtz.Paper.WKB
end
