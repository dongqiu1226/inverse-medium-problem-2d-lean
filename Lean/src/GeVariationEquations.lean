import GeSegmentInverse

/-!
Appendix B.2, lines 2991–2999. Classification C.
Endpoint conditions and the ODE commute with parameter
differentiation at every interior parameter in the window.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def columnAt (x : Trajectory) (l : Fin 2) : Multiplier :=
  fun t s ↦ x t s l

def changeAt (x : Trajectory) (s : ℝ) (n : ℕ) (t : ℝ) (l : Fin 2) :=
  momentAt (columnAt x l) s n t

variable {M : MetricFamily} {z z' : Plane} {x p : Trajectory} {g : Multiplier}
  {N n J : ℕ} {t s B : ℝ} {l : Fin 2}

theorem RayC.velocity (hp : RayC N p) (hg : RayC N g) :
    RayC N (velocityRay p g) := by
  intro t ht s hs
  filter_upwards [hg _ ht _ hs,hp _ ht _ hs] with y hy hz
  exact hy.smul hz

theorem RayC.component (hx : RayC N x) (l : Fin 2) : RayC N (columnAt x l) :=
  fun _ ht _ hs ↦ (hx _ ht _ hs).column l

theorem RayC.variation (hx : RayC N x) (hs : s ∈ Window) (hn : n+1 ≤ N) (l : Fin 2) :
    ContinuousOn (fun t ↦ changeAt x s n t l) seg :=
  moment_continuous (hx.component l) hs hn

theorem first_evolution (hr : RayFamily (J+2) M z z' x p g) (l : Fin 2) :
    evolves (columnAt x l) (columnAt (velocityRay p g) l) := by
  intro t ht s hs
  have hx : HasDerivAt (fun u ↦ x u s) (velocityRay p g t s) t :=
    (hr.2.2.2.2.2 _ ht _ hs).1
  exact scalar_component hx l

theorem second_evolution (hr : RayFamily (J+2) M z z' x p g)
    (hc : WindowC (J+3) M) (hf : NearFlat (1/2) M) (l : Fin 2) :
    evolves (columnAt (velocityRay p g) l) (fun t s ↦ acceleration M x p g t s l) := by
  intro t ht s hs
  have hz := K_sub_U (hr.2.2.2.2.1 t (inside ht) s hs).1
  have hm := (hf.pinched le_rfl hs hz).1
  exact canonical_acceleration hr hc ht hs (lt_of_lt_of_le (by norm_num) hm) l

theorem fixed_change (hs : s ∈ Window) (hn : 0 < n)
    (he : ∀ u ∈ Window, x t u = z) : changeAt x s n t l = 0 := by
  have hu : columnAt x l t =ᶠ[𝓝 s] (fun _ ↦ z l) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
    exact congrArg (fun y : Plane ↦ y l) (he u hu)
  rw [changeAt,momentAt,rc_congr hu,rc_const,if_neg hn.ne']

theorem variation_control (hr : RayFamily (J+2) M z z' x p g)
    (hc : WindowC (J+3) M) (hf : NearFlat (1/2) M)
    (hn : 0 < n) (hj : n ≤ J+1) (hs : s ∈ Window)
    (ha : ∀ t ∈ interiorTime, |rc (fun u ↦ acceleration M x p g t u l) s n| ≤ B) :
    ∀ t ∈ seg, |changeAt x s n t l| ≤ B ∧ |changeAt (velocityRay p g) s n t l| ≤ B := by
  have h₁ := (first_evolution hr l).segment (hr.1.component l)
    (by omega : n+1 ≤ J+2) hs
  have hv := (hr.2.1.velocity hr.2.2.1).component l
  have h₂ := (second_evolution hr hc hf l).segment hv (by omega : n+1 ≤ J+2) hs
  exact two_ends h₁ h₂
    (fixed_change hs hn (fun _ hu ↦ (hr.2.2.2.1 _ hu).1))
    (fixed_change hs hn (fun _ hu ↦ (hr.2.2.2.1 _ hu).2)) ha

#print axioms RayC.velocity
#print axioms RayC.component
#print axioms RayC.variation
#print axioms first_evolution
#print axioms second_evolution
#print axioms fixed_change
#print axioms variation_control
end Helmholtz.Concentration.BTwo.Ge
end
