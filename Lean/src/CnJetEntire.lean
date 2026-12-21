import CnHelmholtzGraph
import CnRepresentative

/-!
Lemma 3.1, lines 572–579 and 618–620. Use the faithful H² graph
realization by the function and its six first and second derivative entries.
All coordinates are extended by zero as L² functions. No zero trace is
required of the original function.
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


def JetEntire (F : ℂ → Field) :=
  ∃ hc : ∀ z, Continuous (F z), ∃ D : Fin 2 → ℂ → Space,
    ∃ Q : Fin 2 → Fin 2 → ℂ → Space,
      Differentiable ℂ (fun z ↦ (LiftedDisk F hc z,
        (fun i ↦ D i z),fun i j ↦ Q i j z)) ∧
      ∀ z, (∀ i, WeakPartial 6 i (F z) (D i z)) ∧
        (∀ i j, WeakPartial 6 j (D i z) (Q i j z)) ∧
        (∀ i, trim 6 (D i z) = D i z) ∧
        (∀ i j, trim 6 (Q i j z) = Q i j z)

def FullLift (A : Set Medium) (C T : ℝ) :=
  ∀ n ∈ A, ∀ H : Field, MemLp H 2 (volume.restrict (ball 7)) →
    LocalEquation 7 1 0 H → ∃ F, EntireFamily n H C T F ∧ JetEntire F

theorem FullLift.forget {A : Set Medium} {C T : ℝ} (h : FullLift A C T) :
    SolvesEntire A C T := by
  intro n hn H hm he
  obtain ⟨F,hF,_⟩ := h n hn H hm he
  exact ⟨F,hF⟩

variable {n : Medium} {H : Field} {D C B T : ℝ} {U : ℂ → Space}
variable {J : FirstOperator 7} {L : SecondOperator 7}

theorem jet_curve (hg : GraphOperators 6 7 C J L)
    (p : ℂ → localGraph 7) (hp : Differentiable ℂ p)
    {F : ℂ → Field} (hc : ∀ z, Continuous (F z))
    (he : ∀ z, SameDisk 6 (graphFirst 7 (p z)) (F z)) :
    Differentiable ℂ (LiftedDisk F hc) ∧ JetEntire F := by
  have ha : LiftedDisk F hc = fun z ↦ trim 6 (graphFirst 7 (p z)) :=
    funext fun z ↦ (trim_rep (hc z) (he z)).symm
  have hd : Differentiable ℂ (LiftedDisk F hc) := by
    rw [ha]
    exact (trim 6).differentiable.comp ((graphFirst 7).differentiable.comp hp)
  refine ⟨hd,hc,fun i z ↦ J i (p z),fun i j z ↦ L i j (p z),?_,?_⟩
  · have h₁ : Differentiable ℂ (fun z i ↦ J i (p z)) :=
      differentiable_pi.mpr (fun i ↦ (J i).differentiable.comp hp)
    have h₂ : Differentiable ℂ (fun z i j ↦ L i j (p z)) :=
      differentiable_pi.mpr (fun i ↦ differentiable_pi.mpr
        (fun j ↦ (L i j).differentiable.comp hp))
    exact hd.prodMk (h₁.prodMk h₂)
  · intro z
    have hh := hg (p z)
    exact ⟨fun i ↦ (hh.1 i).change (he z),hh.2.1,hh.2.2.1,hh.2.2.2.1⟩

theorem lift_curve (hex : DiskExtension) (hpl : L1Plancherel) (hi : PlaneInversion)
    (hg : GraphOperators 6 7 C J L) (hC : 0 < C)
    (hn : Continuous n) (hb : ∀ x, |n x| ≤ B) (h : L2Lift n H D T U) :
    ∃ F, EntireFamily n H (ellipticCost B C D) T F ∧ JetEntire F := by
  let p := wholeCurve hn hb h
  obtain ⟨_,_,hw⟩ := representative_cost hex hpl hi (by norm_num : (0:ℝ) < 6)
  have ht (z : ℂ) :
      ∃ v : Field, Htwo 6 v (ellipticCost B C D*(1+‖z‖)^3*
        Real.exp (T*|z.im|)*diskNorm 7 H) ∧ SameDisk 6 (U z) v := by
    obtain ⟨v,hv,he,_,_⟩ := hw _ _ (graph_weak hg (p z))
    exact ⟨v,hv.mono (wholeCurve_bound hn hb h hC z),he⟩
  choose F hF hE using ht
  have hc : ∀ z, Continuous (F z) := fun z ↦ (hF z).1
  obtain ⟨hd,hj⟩ := jet_curve hg p (wholeCurve_holo hn hb h) hc hE
  refine ⟨F,⟨hc,hd,?_,?_⟩,hj⟩
  · filter_upwards [h.2.1,hE 0] with x hx he hx'
    exact (he hx').symm.trans (hx (by linarith))
  · intro z
    have hh : LocalEquation 6 n z (U z) := by
      intro φ hφ
      exact (h.2.2 z).1 φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans
        (Metric.ball_subset_ball (by norm_num : (6:ℝ) ≤ 7))⟩
    exact ⟨hh.change (hE z),hF z⟩

#print axioms FullLift.forget
#print axioms jet_curve
#print axioms lift_curve

end Helmholtz.Direct.Comparison
end
