import NextA2Centres
import HourRowEntry

/-! A common neighborhood and a common positive scale for the two
smoothed coefficients. Only the C¹ jet of a limit medium is used. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (FirstBound HolderGrad first_enlarge)
open Helmholtz.Paper.SmoothRows (smoothAt rho)
open Helmholtz.Concentration.Virial (C1Close flatOutside)
open Helmholtz.WaveWindow.Control (LimitCompact)
open Helmholtz.Data (Medium)
open Helmholtz.HourD (media limits limits_first limits_include limits_closed compact_limits jetCap)
open scoped ContDiff Topology

structure Cohort (S : Set Medium) (G : Set Coeff) (a D A : ℝ) : Prop where
  compact : LimitCompact G G
  contains : media S ⊆ G
  lower : 0 < a
  upper : a ≤ D
  cap : 1 ≤ D
  holder : 0 ≤ A
  floor : ∀ m ∈ G, ∀ x, a ≤ m x
  first : ∀ m ∈ G, FirstBound m D
  mod : ∀ m ∈ G, HolderGrad m A (1/4)
  exterior : ∀ m ∈ G, flatOutside m 1

variable {S : Set Medium} {G : Set Coeff} {m n : Coeff}
  {a b D A ε η δ h : ℝ} {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem limits_cohort (ha : 0 < a)
    (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hA : 0 ≤ A) (hd : ∀ u ∈ S, ContDiff ℝ 1 u.n)
    (hh : ∀ u ∈ S, ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ A*‖x-y‖^(1/4:ℝ)) :
    Cohort S (limits S a b) a (max (max 1 a) (jetCap b A)) A := by
  have hm := fun m hm => limits_first (A:=S) (b:=b) ha hA hh (m:=m) hm
  exact ⟨limits_closed (compact_limits ha hb hA hd hh),limits_include hb hd,ha,
    (le_max_right _ _).trans (le_max_left _ _),(le_max_left _ _).trans (le_max_left _ _),
    hA,fun _ h x => (h.2.1 x).1,fun m h => first_enlarge (hm m h).1.1 (le_max_right _ _),
    fun m h => (hm m h).2,fun m h => (hm m h).1.2⟩

namespace Cohort
variable (H : Cohort S G a D A)
include H

theorem incl {u : Medium} (hu : u ∈ S) : u.n ∈ G := H.contains ⟨u,hu,rfl⟩

theorem uniform (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (he : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ m ∈ G,
      C1Close (smoothAt μ m h) m ε := by
  obtain ⟨h₀,hh₀,hu⟩ := signed_close hμ (zero_le_one.trans H.cap) H.holder
    (by norm_num : (0:ℝ) < 1/4) he
  exact ⟨h₀,hh₀,fun h hh hs m hm => hu h hh hs m (H.first m hm) (H.mod m hm)⟩

theorem range (hm : m ∈ G) {f : Coeff} (hf : FirstBound f (2*D))
    (hc : C1Close f m ε) (he : ε ≤ a/2) (x : Plane) : f x ∈ Icc (a/2) (2*D) := by
  refine ⟨?_,(le_abs_self _).trans (hf.bound _)⟩
  linarith [(abs_le.mp (hc x).1).1,H.floor m hm x]

theorem smoothed (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hm : m ∈ G) (hn : n ∈ G) (hh : 0 < h)
    (h₁ : C1Close (smoothAt μ m h) m ε) (h₂ : C1Close (smoothAt μ n h) n ε)
    (he : ε ≤ a/2) (hp : C1Close m n δ) (hd : ε+δ+ε ≤ η) :
    EligiblePair (smoothAt μ m h) (smoothAt μ n h) (a/2) (2*D) (2*D) η := by
  have hr := Real.rpow_nonneg hh.le rho
  have hf : FirstBound (smoothAt μ m h) (2*D) := signed_first hμ (H.first m hm) hr
  have hg : FirstBound (smoothAt μ n h) (2*D) := signed_first hμ (H.first n hn) hr
  have ht := close_mono (close_triangle (close_triangle h₁ hp) (close_symm h₂)) hd
  exact ⟨⟨⟨H.range hm hf h₁ he,H.range hn hg h₂ he⟩,
    hf.cd.continuous,hg.cd.continuous,raw_lipschitz hf,raw_lipschitz hg⟩,
    fun x => (ht x).1⟩

end Cohort

def leftAt (μ : Measure Plane) (i : Subtype (nearClass S δ)) := smoothAt μ i.val.1.n
def rightAt (μ : Measure Plane) (i : Subtype (nearClass S δ)) := smoothAt μ i.val.2.n

structure Assignment (S : Set Medium) (μ : Measure Plane) (a D η δ H : ℝ) {M : ℕ}
    (w : Fin M → Coeff) (r : Fin M → ℝ) where
  code : Subtype (nearClass S δ) → Fin M
  near : 0 < δ
  scale : 0 < H
  pair : ∀ i : Subtype (nearClass S δ), ∀ h, 0 < h → h ≤ H →
    EligiblePair (leftAt μ i h) (rightAt μ i h) (a/2) (2*D) (2*D) η
  nearby : ∀ i h, 0 < h → h ≤ H →
    C1Close (leftAt μ i h) (w (code i)) (r (code i)) ∧
    C1Close (rightAt μ i h) (w (code i)) (r (code i))

theorem assignment (H : Cohort S G a D A) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hp : 0 < η)
    {M : ℕ} {w : Fin M → Coeff} {r : Fin M → ℝ} (hr : ∀ j, 0 < r j)
    (hw : ∀ m ∈ G, ∃ j, C1Close m (w j) (r j/4)) :
    ∃ δ h₀ : ℝ, Nonempty (Assignment S μ a D η δ h₀ w r) := by
  classical
  obtain ⟨R,hR,hR'⟩ := common_small r hr
  let t := min (min (R/4) (η/4)) (a/2)
  have ha := H.lower
  have ht : 0 < t := by unfold t; positivity
  have h₁ : t ≤ R/4 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : t ≤ η/4 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : t ≤ a/2 := min_le_right _ _
  obtain ⟨h₀,hh₀,hs⟩ := H.uniform hμ ht
  choose code hcode using fun i : Subtype (nearClass S t) => hw _ (H.incl i.property.1)
  refine ⟨t,h₀,⟨⟨code,ht,hh₀,?_,?_⟩⟩⟩
  · intro i h hh hu
    have hm := H.incl i.property.1
    have hn := H.incl i.property.2.1
    exact H.smoothed hμ hm hn hh (hs h hh hu _ hm) (hs h hh hu _ hn) h₃
      (show C1Close _ _ t from i.property.2.2) (by linarith)
  intro i h hh hu
  have hm := hs h hh hu _ (H.incl i.property.1)
  have hn := hs h hh hu _ (H.incl i.property.2.1)
  have hr' := hR' (code i)
  have hc : C1Close i.val.1.n i.val.2.n t := i.property.2.2
  exact ⟨close_mono (close_triangle hm (hcode i)) (by linarith),
    close_mono (close_triangle hn (close_triangle (close_symm hc) (hcode i))) (by linarith)⟩

end Helmholtz.Nontrapping.ShellGain.Arc
end
