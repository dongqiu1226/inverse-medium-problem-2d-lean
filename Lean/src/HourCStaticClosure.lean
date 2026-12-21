import HourCStaticOuter

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


/-!
The radius of the exterior truncation is fixed before taking the
limiting medium and the mesh. The constants for a finite phase cover
are chosen simultaneously, including the empty cover and order zero.
-/
set_option maxHeartbeats 1600000 in
theorem symbol_rules (ref : ClassicalRules) : SymbolRules := by
  intro m u w B D χ T ε hm hu hw H hT he p U ho hη hp heq b hb hw'
  obtain ⟨R,hR,hr⟩ := input_radius hm hw H
  refine ⟨R,hR,?_⟩
  intro σ a hl α hα hk ha hsep
  obtain ⟨C,hC,hv,hband⟩ := choose_band hl hk.isCompact he ho ha
  obtain ⟨_,hwin⟩ := window_limited hR hb.le hT
  have hk' : HasCompactSupport (window R b T - α) := hwin.pure.compact.sub hk
  filter_upwards [hband] with d hd
  obtain ⟨hd,hu',hε,hB⟩ := hd
  intro j z f hz hf hs v hν N
  have hen (i : Fin j) := endpoints ref.locality hm hl hu hw H hB hε (hz i) (hf i) (hs i) N
  have hin (r : Fin j × Fin j) := inner_estimates ref hm hl hd hu' hν
    (hz r.2) (hv _ (hz r.2)) hB heq (hf r.2) (hs r.2) (hf r.1) (hs r.1) N
  have hsep' := spectral_window ref.locality hm hl p (hwin.smooth.sub hα) hk' hsep N
  have hout := outer_estimates ref hm hl hw H p hr hR hb.le hT N
  filter_upwards [eventually_all.mpr hen,eventually_all.mpr hin,hsep',hout]
    with E h₁ h₂ h₃ h₄
  filter_upwards [eventually_all.mpr h₁,eventually_all.mpr h₂,h₃,h₄]
    with l g₁ g₂ g₃ g₄ t ht
  exact ⟨fun i => (g₁ i).1,fun i => (g₁ i).2,g₃,g₄ t,fun i k => g₂ (i,k) t⟩

theorem calculus (ref : ClassicalRules) : P1S4Moving.Calculus :=
  (symbol_rules ref).calculus

#print axioms symbol_rules
#print axioms calculus
end Helmholtz.StaticConstruction
end
