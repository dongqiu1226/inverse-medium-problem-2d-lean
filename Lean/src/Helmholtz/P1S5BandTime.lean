import Helmholtz.P1S5Signs
import Helmholtz.P1S5Link

/-!
Class C. Lemma 5.9, source/main.tex 3140–3157.
Separated paths in a single spectral half. Pointwise multiplication and
real time integration preserve this class of angular functions.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Finset
set_option maxHeartbeats 1150000

inductive SidePath (σ : Bool) : Path → Prop
  | term {a f : ℝ → ℂ} : Continuous a → Signed σ f → SidePath σ (fun s θ => a s*f θ)
  | add {f g : Path} : SidePath σ f → SidePath σ g →
      SidePath σ (fun s θ => f s θ + g s θ)

variable {σ : Bool} {f g : Path}

theorem SidePath.static {u : ℝ → ℂ} (hu : Signed σ u) :
    SidePath σ (fun _ => u) := by
  simpa using SidePath.term (a:=fun _ => (1:ℂ)) continuous_const hu

theorem SidePath.zero (σ : Bool) : SidePath σ (fun _ _ => 0) :=
  SidePath.static (Signed.zero σ)

theorem SidePath.eval (hf : SidePath σ f) (s : ℝ) : Signed σ (f s) := by
  induction hf with
  | term _ hu => exact hu.scale _
  | add _ _ ih jh => exact ih.add jh

theorem SidePath.time (hf : SidePath σ f) (θ : ℝ) : Continuous (fun s => f s θ) := by
  induction hf with
  | term hc _ => exact hc.mul continuous_const
  | add _ _ ih jh => exact ih.add jh

theorem SidePath.scale (hf : SidePath σ f) (c : ℂ) :
    SidePath σ (fun s θ => c*f s θ) := by
  induction hf with
  | @term a f ha hu =>
    simpa only [Pi.mul_apply,mul_assoc] using SidePath.term (continuous_const.mul ha)
      (a:=fun s => c*a s) hu
  | add _ _ ih jh =>
    simp only [mul_add]
    exact ih.add jh

theorem SidePath.mul (hf : SidePath σ f) (hg : SidePath σ g) :
    SidePath σ (fun s θ => f s θ*g s θ) := by
  induction hf with
  | @term a f ha hu =>
    induction hg with
    | @term b g hb hv =>
      convert SidePath.term (ha.mul hb) (hu.mul hv) using 1
      funext s θ
      simp only [Pi.mul_apply]
      ring
    | add _ _ ih jh =>
      simp only [mul_add]
      exact ih.add jh
  | add _ _ ih jh =>
    simp only [add_mul]
    exact ih.add jh

theorem SidePath.sum {ι : Type*} {S : Finset ι} {F : ι → Path}
    (h : ∀ i ∈ S, SidePath σ (F i)) :
    SidePath σ (fun s θ => ∑ i ∈ S, F i s θ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using SidePath.zero σ
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem SidePath.primitive (hf : SidePath σ f) : SidePath σ (integrate f) := by
  induction hf with
  | @term a f ha hu =>
    have hc : Continuous (fun t => ∫ s in (0:ℝ)..t, a s) :=
      continuous_iff_continuousAt.mpr fun t =>
        (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
          ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).continuousAt
    convert SidePath.term hc hu using 1
    funext t θ
    simp only [integrate,intervalIntegral.integral_mul_const]
  | @add f g h k ih jh =>
    convert ih.add jh using 1
    funext t θ
    exact intervalIntegral.integral_add ((h.time θ).intervalIntegrable 0 t)
      ((k.time θ).intervalIntegrable 0 t)

#print axioms SidePath.static
#print axioms SidePath.zero
#print axioms SidePath.eval
#print axioms SidePath.time
#print axioms SidePath.scale
#print axioms SidePath.mul
#print axioms SidePath.sum
#print axioms SidePath.primitive
end Helmholtz.P1S5Flow
end
