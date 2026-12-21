import ScHamiltonMesh

/-!
Lemmas 4.2, 4.6–4.8. One compactness threshold works
for both signs, every endpoint box, and a continuum of
travel times. The discarded condition is checked against
rays of the reference medium.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


def badGraph (m : Fn) (σ r : ℝ) : Set (Phase × ℝ × Phase) :=
  {q | ∀ z : Ray, actual m z →
    r ≤ max (dist (z 0) q.1) (dist (z (σ*q.2.1)) q.2.2)}

def FlowNear (m : Fn) (r t : ℝ) (A B : Set Phase) : Prop :=
  ∃ z : Ray, actual m z ∧ ∃ x ∈ A, ∃ y ∈ B,
    dist (z 0) x ≤ r ∧ dist (z t) y ≤ r

def hitTime (t : ℝ) : Set (Phase × ℝ × Phase) := {q | q.2.1 = t}

def Fits (m : Fn) (D r δ : ℝ) : Prop :=
  ∀ d ε : ℝ, 0 < d → d < δ → 0 ≤ ε → ε < δ →
  ∀ σ : ℝ, |σ| = 1 → ∀ t : ℝ, ∀ A B : Set Phase,
    KeepTime (signedField m σ) A B (hitTime t) D d ε → FlowNear m r (σ*t) A B

variable {m : Fn} {D σ r : ℝ}

theorem bad_closed (m : Fn) (σ r : ℝ) : IsClosed (badGraph m σ r) := by
  unfold badGraph
  simp only [setOf_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro hz
  have hc := actual_continuous hz
  exact isClosed_le continuous_const ((continuous_const.dist continuous_fst).max
    ((hc.comp (continuous_const.mul (continuous_fst.comp continuous_snd))).dist (continuous_snd.comp continuous_snd)))

theorem unsigned_fit (compact : ArcCompactness Phase) (hf : CompleteFlow m)
    (hd : ContDiff ℝ 1 m) (hm : ∀ x, 0 < m x) (hr : 0 < r) (σ D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d ε : ℝ, 0 < d → d < δ → 0 ≤ ε → ε < δ →
      ∀ t : ℝ, ∀ A B : Set Phase,
        KeepTime (signedField m σ) A B (hitTime t) D d ε → FlowNear m r (σ*t) A B := by
  have hno (t : ℝ) (_ : t ∈ Icc 0 D) (z : Ray) (hz : actual m z) :
      (z 0,t,z (σ*t)) ∉ badGraph m σ r := by
    intro h
    have hh := h z hz
    simp only [dist_self,max_self] at hh
    exact hr.not_ge hh
  obtain ⟨δ,hp,hu⟩ := exclude_hamilton (A := univ) (B := univ)
    compact hf hd hm (bad_closed m σ r) hno
  refine ⟨δ,hp,?_⟩
  rintro d ε hd' hδ he he' t A B ⟨c,hc⟩
  change c.T = t at hc
  subst t
  have hn : ¬ (c.z 0,c.T,c.z c.L) ∈ badGraph m σ r := by
    intro h
    exact hu d ε hd' hδ he he' ⟨⟨c.T,c.L,c.z,c.pos,c.time,c.low,c.high,
      mem_univ _,mem_univ _,c.bounded,c.speed,c.edges⟩,h⟩
  change ¬ ∀ z : Ray, actual m z → r ≤
    max (dist (z 0) (c.z 0)) (dist (z (σ*c.T)) (c.z c.L)) at hn
  push_neg at hn
  obtain ⟨z,hz,hl⟩ := hn
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  exact ⟨z,hz,c.z 0,c.left,c.z c.L,c.right,h₁.le,h₂.le⟩

theorem fit_signs (compact : ArcCompactness Phase) (hf : CompleteFlow m)
    (hd : ContDiff ℝ 1 m) (hm : ∀ x, 0 < m x) (hr : 0 < r) (D : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ Fits m D r δ := by
  obtain ⟨a,ha,hp⟩ := unsigned_fit compact hf hd hm hr 1 D
  obtain ⟨b,hb,hn⟩ := unsigned_fit compact hf hd hm hr (-1) D
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro d ε hd' hd'' he he' σ hs
  rcases le_total 0 σ with h | h
  · rw [abs_of_nonneg h] at hs
    rw [hs]
    exact hp d ε hd' (lt_min_iff.mp hd'').1 he (lt_min_iff.mp he').1
  · rw [abs_of_nonpos h] at hs
    rw [show σ = -1 by linarith]
    exact hn d ε hd' (lt_min_iff.mp hd'').2 he (lt_min_iff.mp he').2


/-- A missing propagation means that no center chain fits at
this travel time. Other times in the same interval can connect. -/
theorem timed_miss {δ d ε T : ℝ} {A B : Set Phase}
    (fit : Fits m D r δ) (hd : 0 < d) (hd' : d < δ) (he : 0 ≤ ε) (he' : ε < δ)
    (hs : |σ| = 1) (miss : ¬ FlowNear m r (σ*T) A B) :
    ¬KeepTime (signedField m σ) A B (hitTime T) D d ε :=
  fun h ↦ miss (fit d ε hd hd' he he' σ hs T A B h)

#print axioms bad_closed
#print axioms unsigned_fit
#print axioms fit_signs
#print axioms timed_miss

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
