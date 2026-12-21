import P1S5Launch
import P1S5UniformFlight

/-!
Class C. Lemma 5.5, source/main.tex 1629–1642, 1665–1672.
Select one actual solution and its first exit for each incoming
state and each medium. The upper time is obtained after closing the
family, with no a priori uniform bound on these choices.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Prior Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000
variable {S : Set Medium} {n : Medium} {b R t : ℝ}

def incomingPath (n : Medium) (b : ℝ) (q : ℝ × ℝ) (p : (ℝ → Pair) × ℝ) : Prop :=
  solution n (b • radial (q.1/b)) (entryVelocity b q) p.1 ∧
  0 < p.2 ∧ ‖(p.1 p.2).1‖ = b ∧ (∀ t ∈ Ioo 0 p.2, ‖(p.1 t).1‖ < b) ∧
  ∀ t ∈ Icc 0 p.2, n.n (p.1 t).1 * ‖(p.1 t).2‖^2 = 1

open Classical in
def selected (n : Medium) (b : ℝ) (q : ℝ × ℝ) : (ℝ → Pair) × ℝ :=
  if h : ∃ p, incomingPath n b q p then Classical.choose h else (0,0)

def actualFlow (b : ℝ) : Rays := fun n q => (selected n b q).1
def actualExit (b : ℝ) : ExitTimes := fun n q => (selected n b q).2

theorem physical_flow (hb : 1 < b) (hn : ∀ n ∈ S, SimpleDisc n b) :
    OpticalRays S b (actualFlow b) (actualExit b) := by
  refine ⟨hb,?_⟩
  intro n hn'
  refine ⟨hn n hn',?_⟩
  intro q hq
  have h : ∃ p, incomingPath n b q p := by
    obtain ⟨x,T,hx⟩ := one_ray hb (hn n hn') hq
    exact ⟨(x,T),hx⟩
  change incomingPath n b q (selected n b q)
  rw [selected,dif_pos h]
  exact Classical.choose_spec h

theorem flight_resides {u : Rays} {τ : ExitTimes} (h : OpticalRays S b u τ)
    (hn : n ∈ S) {q : ℝ × ℝ} (hq : q ∈ incomingWindow b)
    (ht : t ≤ τ n q) : resides n b t (u n q) := by
  obtain ⟨hx,_,he,hp,hv⟩ := (h.2 n hn).2 q hq
  refine ⟨hx.2,?_⟩
  intro s hs
  have hs' := hs.2.trans ht
  refine ⟨?_,hv _ ⟨hs.1,hs'⟩⟩
  rcases hs.1.eq_or_lt with h₀|h₀
  · rw [←h₀,hx.1]
    exact (entry_laws h.1 hq).1.le
  rcases hs'.eq_or_lt with h₁|h₁
  · exact h₁.symm ▸ he.le
  exact (hp _ ⟨h₀,h₁⟩).le

theorem uniform_time (hs : SimpleFamily S) (hne : S.Nonempty)
    {u : Rays} {τ : ExitTimes} (h : OpticalRays (range (media hs)) b u τ) :
    ∃ T : ℝ, 0 < T ∧ ∀ a, ∀ᵐ q ∂incomingMeasure b, τ (media hs a) q ≤ T := by
  obtain ⟨T,hT,hr⟩ := uniform_escape hs hne (b:=b) (fun a => (h.2 _ ⟨a,rfl⟩).1)
  refine ⟨T,hT,?_⟩
  intro a
  have hm : MeasurableSet (incomingWindow b) := measurableSet_Ico.prod measurableSet_Ioo
  filter_upwards [ae_restrict_mem hm] with q hq
  exact le_of_not_gt fun ht => hr a _ (flight_resides h ⟨a,rfl⟩ hq ht.le)

#print axioms physical_flow
#print axioms flight_resides
#print axioms uniform_time
end Helmholtz.Interfaces.RayForms
end
