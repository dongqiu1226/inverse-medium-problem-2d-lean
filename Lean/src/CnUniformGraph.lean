import CnJetsOnGraph

/-!
Lemma 3.1. One pair of first and second derivative maps works for
all graph elements. The constant is selected before the medium and
spectral parameter and depends only on the two disk radii.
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


abbrev FirstOperator (R : ℝ) := Fin 2 → (localGraph R →L[ℂ] Space)
abbrev SecondOperator (R : ℝ) := Fin 2 → Fin 2 → (localGraph R →L[ℂ] Space)

def GraphOperators (r R C : ℝ) (J : FirstOperator R) (L : SecondOperator R) :=
  ∀ p : localGraph R, Selected r (graphFirst R p) (fun i ↦ J i p)
    (fun i j ↦ L i j p) (C*(‖graphFirst R p‖+‖graphSecond R p‖))

theorem graph_operators (h : PoissonInteriorL2) (hd : DistributionUnique)
    {r R : ℝ} (hr : 0 < r) (hr' : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∃ J : FirstOperator R, ∃ L : SecondOperator R,
      GraphOperators r R C J L := by
  obtain ⟨C,hC,hc⟩ := h _ _ hr hr'
  have hs (p : localGraph R) := (hc _ _ (graph_relation R p)).zero_extension
  choose D Q hq using hs
  have hb (p : localGraph R) :
      C*(‖graphFirst R p‖+‖graphSecond R p‖) ≤ C*2*‖p‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (graph_size R p) hC.le
  have h₁ (i : Fin 2) : ∃ J : localGraph R →L[ℂ] Space, ∀ p, J p = D p i :=
    weak_operator hd hr i (graphFirst R) (fun p ↦ D p i) (fun p ↦ (hq p).1 i)
      (fun p ↦ (hq p).2.2.1 i) (fun p ↦ ((hq p).coordinate.1 i).trans (hb p))
  choose J hJ using h₁
  have h₂ (i j : Fin 2) : ∃ L : localGraph R →L[ℂ] Space, ∀ p, L p = Q p i j := by
    apply weak_operator hd hr j (J i) (fun p ↦ Q p i j) (B := C*2)
    · intro p
      rw [hJ]
      exact (hq p).2.1 i j
    · exact fun p ↦ (hq p).2.2.2.1 i j
    · exact fun p ↦ ((hq p).coordinate.2 i j).trans (hb p)
  choose L hL using h₂
  refine ⟨C,hC,J,L,?_⟩
  intro p
  have he : (fun i ↦ J i p) = D p := funext fun i ↦ hJ i p
  have hf : (fun i j ↦ L i j p) = Q p := funext fun i ↦ funext fun j ↦ hL i j p
  rw [he,hf]
  exact hq p

theorem graph_weak {r R C : ℝ} {J : FirstOperator R} {L : SecondOperator R}
    (h : GraphOperators r R C J L) (p : localGraph R) :
    WeakTwo r (graphFirst R p) (C*(‖graphFirst R p‖+‖graphSecond R p‖)) :=
  ⟨(Lp.memLp (graphFirst R p)).restrict _,fun i ↦ J i p,fun i j ↦ L i j p,
    (h p).1,(h p).2.1,(h p).2.2.2.2⟩

#print axioms graph_operators
#print axioms graph_weak

end Helmholtz.Direct.Comparison
end
