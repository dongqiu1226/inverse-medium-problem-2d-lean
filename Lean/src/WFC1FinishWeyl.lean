import WFC1FinishLocal

/-! §6.2. The on-axis commutator is controlled by the same ordinary
Weyl calculus that is used in the complementary direction. No
assumption of a quasimode estimate for the projected field is needed. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
variable {A : Op ℂ LocalOp} {lee : LeeFlow (Phase ℂ)}

set_option maxHeartbeats 2300000 in
theorem weyl_local (zero : ZeroEstimate A) (w : UncutPairing A)
    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (law : OffWindow.StandardRules A) : WeylLocal A := by
  refine ⟨?_,law.unit⟩
  intro M D bg ho hd t ht ha hz u hu q hq hc he
  obtain ⟨hm,g,hg,hr,H⟩ := hu
  have hD : D ⊆ Metric.ball (0:ℂ) 4 := subset_closure.trans hd
  have h4 {z : ℂ} (h : z ∈ D) : ‖z‖ < 4 := by simpa [Metric.mem_ball] using hD h
  have hp := pr M (index_pos bg) t ht ha hz u g hm hg H
  have hg₀ {x : ℂ × ℂ} (hx : x.1 ∈ D) : x ∉ WF A t g :=
    quiet_absent ht ha hz loc ho hD hg hr hx
  obtain ⟨f,hf,hf'⟩ := graph_cut w law.regular bg ht hz hm hq hc
  refine ⟨f,hf,?_,hf'⟩
  let v := applySymbol A t q g
  have hv : Moderate t v := cutoff_growth zero ht hz hg hq hc
  have hqg : RapidOn D t v := by
    refine rapid_of_tail ht ha hz loc hv hD (law.infinity.compact t ht ha hz g hg q hq hc) ?_
    intro x hx hx'
    exact hg₀ hx' (ps t ht ha hz g hg q hq hc x hx (h4 hx')).1
  obtain ⟨htail,hgap⟩ := law.weyl M bg t ht ha hz q hq hc u g f hm hg hf H hf'
  have hfg : RapidOn D t (fun n => f n-v n) := by
    refine rapid_of_tail ht ha hz loc (eventual_sub ht hz hf hv) hD htail ?_
    intro x hx hd'
    obtain ⟨hux,hnot⟩ := hgap x (h4 hd') hx
    have hchar := (hp x hux (h4 hd') (hg₀ hd')).1
    exact hnot (OffWindow.vanishing_of_brackets hq (he x hd' hchar))
  intro φ hs hk hp'
  have hr' := (hfg φ hs hk hp').add (hqg φ hs hk hp')
  simpa only [map_sub,sub_add_cancel] using hr'

#print axioms weyl_local
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
