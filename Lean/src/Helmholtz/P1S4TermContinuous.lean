import Helmholtz.P1S4PhysicalBox
import Helmholtz.P1S4LowInputs
import Helmholtz.P1S4LegContinuous

/-! Lemma 4.7, C. Continuity of the two spatial integrals
in output position and the three unscaled times. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.P1Path Helmholtz.P1S4Reference
open Helmholtz.P1S4RawProp
namespace Helmholtz.P1S4Actual

theorem test_integral {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {G : X → Plane → ℂ} (hg : Continuous (Function.uncurry G))
    {q : Plane → ℂ} (hq : Test q) (hz : ∀ a y, q y = 0 → G a y = 0) :
    Continuous (fun a => ∫ y, G a y) := by
  have he (a) : (∫ y, G a y) = ∫ y in tsupport q, G a y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => hz a y (image_eq_zero_of_notMem_tsupport hy))).symm
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous hg hq.compact.isCompact

variable {Z B : Set Phase} {Φ : Flow} {T R l d r : ℝ}

theorem PhysicalBox.term_cont (K : PhysicalBox Z B Φ T R l d r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ q v, Test q → Test v →
    Continuous (fun p : Plane × Times => K.term h p.1 p.2 1 q v) := by
  filter_upwards [K.first.joint,K.second.joint,K.third.joint] with h hf hs ht q v hq hv
  let F := fun z : (Plane × Times) × Plane => fun u =>
    side K.first.W h (-(z.1.2 0)) z.1.1 u * (q u * hub K.second.W h (z.1.2 1) u z.2)
  have hF : Continuous (Function.uncurry F) := by
    let X := ((Plane × Times) × Plane) × Plane
    have h₁ := hf.side_cont (t := fun z : X => -(z.1.1.2 0)) (x := fun z => z.1.1.1)
      (y := Prod.snd) (by unfold X; fun_prop) (by unfold X; fun_prop) continuous_snd
    have h₂ := hs.hub_cont (t := fun z : X => z.1.1.2 1) (x := Prod.snd)
      (y := fun z => z.1.2) (by unfold X; fun_prop) continuous_snd (by unfold X; fun_prop)
    exact h₁.mul ((hq.cont.comp continuous_snd).mul h₂)
  have hi := test_integral hF hq (by intro p y hy; simp [F,hy])
  let G := fun p : Plane × Times => fun y =>
    side K.third.W h (-(p.2 2)) p.1 y * (v y * ∫ u, F (p,y) u)
  have hG : Continuous (Function.uncurry G) :=
    (ht.side_cont (t := fun z : (Plane × Times) × Plane => -(z.1.2 2)) (x := fun z => z.1.1)
      (y := Prod.snd) (by fun_prop) (by fun_prop) continuous_snd).mul
      ((hv.cont.comp continuous_snd).mul hi)
  exact continuous_const.mul (test_integral hG hv (by intro p y hy; simp [hy]))

#print axioms test_integral
#print axioms PhysicalBox.term_cont
end Helmholtz.P1S4Actual
end
