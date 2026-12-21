import Helmholtz.P1S4BoundAmp
import Helmholtz.P1S4Bundle

/-! Lemma 4.4, C. Uniform first-jet control on the momentum
ball. The parameter c+s² keeps the mass strictly positive before
any compactness argument, avoiding boundary derivatives. -/
noncomputable section
open Set Filter Topology Metric ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open scoped Real ContDiff SchwartzMap
namespace Helmholtz.P1S4Amplitudes

def Uniform (u : ℝ → Plane → ℂ) (c C R : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ a ∈ Icc c C, Bound (u a) R A

theorem uniform {u : ℝ → Plane → ℂ} {c : ℝ} (C R : ℝ)
    (hf : ContDiff ℝ ∞ (fun z : Plane × ℝ => u (c+z.2^2) z.1)) :
    Uniform u c C R := by
  let f := fun x : Plane => fun s : ℝ => u (c+s^2) x
  have hc : ContDiff ℝ ∞ (Function.uncurry f) := hf
  have hd := P1S4Bundle.partial_smooth hc
  let K := closedBall (0:Plane) R ×ˢ Icc (0:ℝ) (Real.sqrt (C-c))
  have hk : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hc.continuous.continuousOn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨1+|A|+|B|,by positivity,?_⟩
  intro a ha
  let s := Real.sqrt (a-c)
  have he : a = c+s^2 := by
    unfold s
    rw [Real.sq_sqrt (sub_nonneg.mpr ha.1)]
    ring
  have hs : s ∈ Icc (0:ℝ) (Real.sqrt (C-c)) :=
    ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (sub_le_sub_right ha.2 c)⟩
  have hin (x : Plane) (hx : ‖x‖ ≤ R) : (x,s) ∈ K :=
    ⟨by simpa [mem_closedBall] using hx,hs⟩
  rw [he]
  refine ⟨by positivity,?_,?_,?_⟩
  · exact hc.comp (show ContDiff ℝ ∞ (fun x : Plane => (x,s)) by fun_prop)
  · intro x hx
    exact (hA _ (hin x hx)).trans (by linarith [le_abs_self A,abs_nonneg B])
  intro x hx
  exact (hB _ (hin x hx)).trans (by linarith [le_abs_self B,abs_nonneg A])

def spectral (a : ℝ) (x : Plane) := a * (a+‖x‖^2)⁻¹
def response (a : ℝ) (x : Plane) := ((Real.sqrt a * (a+‖x‖^2)⁻¹:ℝ):ℂ)

theorem uniform_spectral {c : ℝ} (hc : 0 < c) (C R : ℝ)
    {k : ℝ → ℂ} (hk : ContDiff ℝ ∞ k) :
    Uniform (fun a x => k (spectral a x)) c C R := by
  apply uniform
  apply hk.comp
  have ha : ContDiff ℝ ∞ (fun z : Plane × ℝ => c+z.2^2) := by fun_prop
  exact ha.mul ((ha.add (contDiff_fst.norm_sq ℝ)).inv (fun _ => by positivity))

theorem uniform_response {c : ℝ} (hc : 0 < c) (C R : ℝ) :
    Uniform response c C R := by
  apply uniform
  have ha : ContDiff ℝ ∞ (fun z : Plane × ℝ => c+z.2^2) := by fun_prop
  exact Complex.ofRealCLM.contDiff.comp ((ha.sqrt (fun _ => by positivity)).mul
    ((ha.add (contDiff_fst.norm_sq ℝ)).inv (fun _ => by positivity)))

#print axioms uniform
#print axioms uniform_spectral
#print axioms uniform_response
end Helmholtz.P1S4Amplitudes
end
