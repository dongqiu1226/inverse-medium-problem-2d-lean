import HourFRays
import InxElliptic

/-! The exact Duhamel identity is derived on finite spectral windows
from the spherical harmonics rule. No use of an everywhere-defined
unbounded square root, and no assumption about the half-turn phase. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere Helmholtz.Optimality.AngularParity
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X] {S : SphereChart E}
    {C : E →L[ℂ] E} {w d e P : E}

def FiniteWindow (S : SphereChart E) (C : E →L[ℂ] E) :=
  ∃ R : ℕ, ∀ j : ℕ, ∀ v ∈ S.D j, C v ∈ S.D j ∧ (R ≤ j → C v = 0)

theorem FiniteWindow.graph (hc : FiniteWindow S C) (hw : Graph S.D w d) :
    Windowed S.D C w d := by
  obtain ⟨R,hR⟩ := hc
  obtain ⟨a,ha,h₀,h₁⟩ := hw
  refine ⟨Finset.range R,fun j => C (a j),fun j _ => (hR j _ (ha j)).1,?_,?_⟩
  · apply (C.hasSum h₀).unique
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    exact (hR j _ (ha j)).2 (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))
  · have hh : HasSum (fun j => eigen j • C (a j)) (C d) := by
      simpa only [Function.comp_apply,map_smul] using C.hasSum h₁
    apply hh.unique
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [(hR j _ (ha j)).2 (le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))),smul_zero]

theorem FiniteWindow.parity (hc : FiniteWindow S C) (w : E) : C (S.P w) = S.P (C w) := by
  obtain ⟨R,hR⟩ := hc
  obtain ⟨v,hv,hD⟩ := S.degrees.1 w
  have he : (fun j => C (S.P (v j))) = fun j => S.P (C (v j)) := by
    funext j
    rw [(S.degrees.2 j _ (hD j)).1,map_smul,(S.degrees.2 j _ (hR j _ (hD j)).1).1]
  have h₁ : HasSum (fun j => C (S.P (v j))) (C (S.P w)) := C.hasSum (S.P.hasSum hv)
  rw [he] at h₁
  exact h₁.unique (S.P.hasSum (C.hasSum hv))

theorem wave_init (S : SphereChart E) (x : E) : S.U 0 x = x := by
  obtain ⟨v,hv,hD⟩ := S.degrees.1 x
  have h := (S.U 0).hasSum hv
  have he : (fun j => S.U 0 (v j)) = v := by
    funext j
    rw [(S.degrees.2 j _ (hD j)).2,zero_mul,neg_zero,turn_zero,one_smul]
  change HasSum (fun j => S.U 0 (v j)) (S.U 0 x) at h
  rw [he] at h
  exact h.unique hv

theorem finite_continuity (S : SphereChart E) {v g : E} (h : Windowed S.D C v g) :
    Continuous (fun t => S.U (π-t) (C v)) :=
  continuous_iff_continuousAt.mpr fun t => (reverse_derivative S.degrees h t).continuousAt

theorem integral_shift (S : SphereChart E) (T : E →L[ℂ] X)
    (hc : FiniteWindow S C) (h : Graph S.D w d) (h' : Graph S.D d e) (ν : ℝ) :
    T (S.U π (C w)) - turn (-(π*ν)) • T (C w) =
      (-Complex.I) • (∫ t in (0:ℝ)..π, localizedKernel S.U C T ν (Sphere.defect ν w d) t) := by
  let y := Sphere.defect ν w d
  let G := fun t => T (path S.U C ν w t)
  let H := fun t => Complex.I • localizedKernel S.U C T ν y t
  have hd (t : ℝ) : HasDerivAt G (H t) t := by
    have hh := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (path_derivative S.degrees (hc.graph h) ν t)
    change HasDerivAt G (T ((Complex.I * turn (-(t*ν))) • S.U (π-t) (C y))) t at hh
    rw [map_smul,mul_smul] at hh
    exact hh
  have ha : Continuous (fun t => turn (-(t*ν))) :=
    continuous_iff_continuousAt.mpr fun t => (Sphere.phase_derivative ν t).continuousAt
  have hy := finite_continuity S (hc.graph (graph_defect h h' ν))
  have hh : Continuous H := continuous_const.smul (ha.smul (T.continuous.comp hy))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hh.intervalIntegrable 0 π)
  unfold H G at hi
  rw [intervalIntegral.integral_smul,path,path,sub_self,wave_init,sub_zero,zero_mul,
    neg_zero,turn_zero,one_smul,map_smul] at hi
  rw [neg_smul,hi,neg_sub]

def localCost (S : SphereChart E) (C B : E →L[ℂ] E) (T : E →L[ℂ] X)
    (ν η : ℝ) (w d : E) (x y : X) :=
  ‖x - T (C w)‖ +
    (‖T‖ * ‖C‖ * ‖B (Sphere.defect ν w d)‖ + η * ‖Sphere.defect ν w d‖) * π +
    ‖y - T (S.P (C w))‖

theorem localChart (S : SphereChart E) {B : E →L[ℂ] E} {T : E →L[ℂ] X}
    {η : ℝ} (ν : ℝ) (x y : X)
    (hu : ∀ s, ∀ v, ‖S.U s v‖ = ‖v‖)
    (hc : FiniteWindow S C) (h : Graph S.D w d) (h' : Graph S.D d e)
    (hη : 0 ≤ η) (hs : Separated S.U C B T η) :
    LocalChartData S ν x y (localCost S C B T ν η w d x y) := by
  refine ⟨C,B,T,w,Sphere.defect ν w d,‖T‖*‖C‖,η,by positivity,hη,?_,hs,
    integral_shift S T hc h h' ν,le_rfl⟩
  intro s _ v
  refine (T.le_opNorm _).trans ?_
  rw [hu,mul_assoc]
  exact mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _)

theorem local_mono {x y : X} {ν ε ε' : ℝ}
    (h : LocalChartData S ν x y ε) (hle : ε ≤ ε') : LocalChartData S ν x y ε' := by
  obtain ⟨C,B,T,w,d,K,η,hK,hη,hn,hf,hd,he⟩ := h
  exact ⟨C,B,T,w,d,K,η,hK,hη,hn,hf,hd,he.trans hle⟩

theorem directed_mono {r : ℕ} {k ε ε' : ℝ} {rev : Bool} {x y : X}
    (h : DirectedChart S r k rev x y ε) (hle : ε ≤ ε') :
    DirectedChart S r k rev x y ε' :=
  local_mono h hle

theorem read_mono {r i j : ℕ} {k ε ε' : ℝ} {v : Waves area} {y : GlobalWave}
    (h : ReadChart S r k v y i j ε) (hle : ε ≤ ε') : ReadChart S r k v y i j ε' := by
  obtain ⟨d,Q,δ,hQ,hd,he⟩ := h
  exact ⟨d,Q,δ,hQ,hd,he.trans hle⟩

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
