import NextB1Weight

/-! Actual cylinder and actual endpoint change, from one family of
boundary geodesics. The same escape time works for both the physical
flight and the affine minimizer. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Rigidity (Traces)
open Helmholtz.P1S5Prior
open scoped Topology Real ContDiff ENNReal
set_option maxHeartbeats 2300000

variable {b T : ℝ} {n : Medium} {U ρ : Traces} {γ : OpticalComparison.Rays}

def Tube.change (h : Tube b n γ) (a : LapChart b n U) (r : LapRate b n ρ) :
    EndpointChange b where
  endpoint := endpoint b U
  weight := weight b γ ρ ∘ endpoint b U
  region := visible b γ
  C := (h.weight_bound r).choose
  bound := fun q => (h.weight_bound r).choose_spec.2 _
  pos := (h.weight_bound r).choose_spec.1
  measurable := a.measurable
  measurable_weight := (h.weight_meas r).comp a.measurable
  measurable_region := h.closed.measurableSet
  law := h.push a r

theorem Tube.chart (h : Tube b n γ) (a : LapChart b n U) (r : LapRate b n ρ)
    (hT : ∀ y, L γ y ≤ T) :
    CylinderChart h.cylinder (h.change a r) n (actualFlow b) (actualExit b) T := by
  refine ⟨⟨boxK b,compact_box b,(ae_window b).mono (fun q hq => endpoint_mem a hq)⟩,
    fun z hz => h.near (lt_of_not_ge hz) T,?_⟩
  filter_upwards [ae_window b] with q hq
  have hhit := a.hits hq
  have hv := (h.same a.simple hq hhit).2
  exact ⟨hv.symm.trans_le (hT _),fun _ ht => h.transit a.simple hq hhit ht.1⟩

theorem Tube.joint (h : Tube b n γ) : OpticalComparison.Joint γ := by
  let f : ArcPair × ℝ → ArcPair × ℝ := fun p => (p.1,max 0 (min 1 p.2))
  have hf : Continuous f := continuous_fst.prodMk
    (continuous_const.max (continuous_const.min continuous_snd))
  have hd (p : ArcPair × ℝ) :
      deriv (γ p.1.1 p.1.2) p.2 = fderiv ℝ (tube γ) p (0,1) :=
    ((h.position.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1,t)) (l := tube γ) p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv
  refine ⟨h.position.continuous.comp hf,?_⟩
  have hc : Continuous (fun p => fderiv ℝ (tube γ) p (0,1)) :=
    (h.position.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have he : (fun p : ArcPair × ℝ => deriv (γ p.1.1 p.1.2) (max 0 (min 1 p.2))) =
      (fun p => fderiv ℝ (tube γ) p (0,1)) ∘ f :=
    funext fun p => hd (f p)
  rw [he]
  exact hc.comp hf

theorem common_clock {S : Set Medium} (hs : SimpleFamily S) (hne : S.Nonempty)
    (h : ∀ a, SimpleDisc (media hs a) b) :
    ∃ T : ℝ, 0 < T ∧ ∀ a γ, Tube b (media hs a) γ → ∀ z, L γ z ≤ T := by
  obtain ⟨T,hT,hn⟩ := uniform_escape hs hne h
  exact ⟨T,hT,fun a _ ht => ht.bound hT (hn a)⟩

#print axioms Tube.chart
#print axioms Tube.joint
#print axioms common_clock
end Helmholtz.Simple.Upper.Incoming.Boundary
end
