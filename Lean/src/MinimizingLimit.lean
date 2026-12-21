import MatchedRays

/- Continuous dependence of the minimizing arcs selected from a
locally defined family. Outside the parameter neighborhood the arbitrary
extension is never used in a mathematical conclusion. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

def joins (m : Plane → ℝ) (x y : Plane) (X P : ℝ → Plane) (T : ℝ) : Prop :=
  T ∈ Ioc (0:ℝ) 2 ∧ X 0 = x ∧ X T = y ∧ solves m X P ∧ energy m X P 0 = 1 ∧
    (∀ u ∈ Icc 0 T, ‖X u‖ ≤ 1/3) ∧ IsLeast (values m x y) (2*T)

theorem local_choice {m : ℝ → Plane → ℝ} {x y : Plane}
    (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), opticalMinimum (m t)) :
    ∃ X P : ℝ → ℝ → Plane, ∃ T : ℝ → ℝ,
      ∀ᶠ t in 𝓝 (0:ℝ), joins (m t) x y (X t) (P t) (T t) := by
  classical
  have hu (t : ℝ) : ∃ X P : ℝ → Plane, ∃ T : ℝ,
      opticalMinimum (m t) → joins (m t) x y X P T := by
    by_cases ht : opticalMinimum (m t)
    · obtain ⟨X,P,T,hT,hx',hy',hs,he,hb,hl,_⟩ := ht x hx y hy hxy
      exact ⟨X,P,T,fun _ => ⟨hT,hx',hy',hs,he,hb,hl⟩⟩
    exact ⟨0,0,0,fun ho => (ht ho).elim⟩
  choose X P T hh using hu
  exact ⟨X,P,T,h.mono (fun t ht => hh t ht)⟩

theorem joins.realization {m : Plane → ℝ} {x y : Plane}
    {X P : ℝ → Plane} {T : ℝ} (h : joins m x y X P T)
    (hm : Coefficient m 2) (hl : ∀ z, 1/2 ≤ m z) :
    path x y (fun s => X (T*s)) ∧ IsLeast (values m x y) (2*T) ∧
      ∀ s ∈ seg, cost m (fun u => X (T*u)) s = 2*T := by
  obtain ⟨ht,hx,hy,hs,he,hb,hL⟩ := h
  obtain ⟨hp,hv⟩ := flight_data hm hl hs he ht hb
  rw [hx,hy] at hp
  exact ⟨hp,hL,hv⟩

theorem minimizing_limit {m : ℝ → Plane → ℝ}
    {X P : ℝ → ℝ → Plane} {T : ℝ → ℝ} {x y : Plane}
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), Coefficient (m t) 2)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝 (0:ℝ), C1Close (m 0) (m t) δ)
    (h₀ : ∀ z, |m 0 z-1| ≤ 1/2000) (h₁ : ∀ z, ‖fderiv ℝ (m 0) z‖ ≤ 1/2000)
    (hf : ∀ z w, |m 0 z-m 0 w| ≤ ‖z-w‖/2000)
    (hD : ∀ z w, ‖fderiv ℝ (m 0) z - fderiv ℝ (m 0) w‖ ≤ ‖z-w‖/2000)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), joins (m t) x y (X t) (P t) (T t))
    (u : ℝ) (hu : u ∈ seg) :
    Tendsto (fun t => X t (T t*u)) (𝓝 0) (𝓝 (X 0 (T 0*u))) := by
  obtain ⟨ht,hx,hy,hs,he,_⟩ := h.self_of_nhds
  have hp := comparisonRate_pos
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (1/4) (ε/(8*comparisonRate))
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd' : 4*comparisonRate*δ < ε := by
    have hle : δ ≤ ε/(8*comparisonRate) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 8*comparisonRate)).mp hle]
  filter_upwards [h,hm,hc δ hd] with t h' hm' hh
  obtain ⟨ht',hx',hy',hs',he',_⟩ := h'
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt (two_point_continuity hm.self_of_nhds hm' h₀ h₁ hf hD hd.le
    (min_le_left _ _) hh hs hs' he he' (hx.trans hx'.symm)
    ⟨ht.1.le,ht.2⟩ ⟨ht'.1.le,ht'.2⟩ (hy.trans hy'.symm) hu) hd'

#print axioms local_choice
#print axioms joins.realization
#print axioms minimizing_limit
end Helmholtz.Concentration.Virial
end
