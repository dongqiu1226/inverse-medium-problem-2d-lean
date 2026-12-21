import Helmholtz.P1S5JetLimit

/-!
Class C. Lemma 5.5, source/main.tex 1665–1668.
Compact-open convergence gives global C⁴ convergence because the jets
of all the media agree outside the closed disk. Apply the original
C² closure condition to the underlying scalar function.
-/
noncomputable section
namespace Helmholtz.P1S5Prior
open Helmholtz.Data Helmholtz.Interfaces Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1500000

theorem exterior_jet (n m : Medium) (x : Plane) (hx : 1 < ‖x‖) :
    jet n.n x = jet m.n x := by
  have he : n.n =ᶠ[𝓝 x] m.n := by
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hx)] with y hy
    exact (n.exterior y (le_of_lt hy)).trans (m.exterior y (le_of_lt hy)).symm
  funext i
  exact (he.iteratedFDeriv ℝ i.val).eq_of_nhds

theorem approach_of_closure {S : Set Medium} {g : Section}
    (hg : g ∈ closure (family S)) :
    ∃ F : ℕ → Medium, (∀ n, F n ∈ S) ∧ Approach (fun n => (F n).n) g := by
  obtain ⟨G,hG,ht⟩ := mem_closure_iff_seq_limit.mp hg
  choose F hf he using hG
  refine ⟨F,hf,?_⟩
  intro K hK
  have hh := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht K hK
  have eq : (fun n => (G n : Plane → Jet)) = fun n => jet (F n).n := funext he
  rwa [← eq]

theorem approach_global {F : ℕ → Medium} {g : Section}
    (h : Approach (fun n => (F n).n) g) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Plane, ‖jet (F n).n x - g x‖ < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (h _ (isCompact_closedBall (0:Plane) 1)) ε he] with n hn
  intro x
  rcases le_or_gt ‖x‖ 1 with hx|hx
  · have ht := hn x (by simpa using hx)
    rwa [dist_comm,dist_eq_norm] at ht
  have hl : Tendsto (fun _ : ℕ => jet (F n).n x) atTop (𝓝 (g x)) :=
    ((h _ (isCompact_singleton (x:=x))).tendsto_at (mem_singleton x)).congr
      (fun m => exterior_jet (F m) (F n) x hx)
  have heq : jet (F n).n x = g x := tendsto_nhds_unique tendsto_const_nhds hl
  rwa [heq,sub_self,norm_zero]

theorem realize {S : Set Medium} (hs : SimpleFamily S) {g : Section}
    (hg : g ∈ closure (family S)) :
    ∃ n : Medium, n.n = value g ∧ SimpleDisc n 1 ∧ ContDiff ℝ 4 n.n ∧ jet n.n = g := by
  obtain ⟨_,_,hr⟩ := uniform_fourth hs
  obtain ⟨F,hF,h⟩ := approach_of_closure hg
  have hd (k : ℕ) : ContDiff ℝ (4:ℕ) (F k).n := by simpa using (hr _ (hF k)).1
  have hv := h.smooth hd
  have hc : ContDiff ℝ 2 (value g) := hv.of_le (by norm_num)
  have he : jet (value g) = (g : Plane → Jet) := by
    funext x i
    exact congrFun (h.identify hd i.val (by omega)) x
  have hu (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ j : ℕ, j ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ j (F k).n x - iteratedFDeriv ℝ j (value g) x‖ < ε := by
    filter_upwards [approach_global h ε hε] with k hk
    intro j hj x
    have hh := hk x
    rw [← he] at hh
    exact (norm_le_pi_norm _ (⟨j,by omega⟩ : Fin 5)).trans_lt hh
  obtain ⟨n,hn,hs'⟩ := hs.2 F (value g) hF hc hu
  exact ⟨n,hn,hs',by rw [hn];simpa using hv,by rw [hn,he]⟩

#print axioms exterior_jet
#print axioms approach_of_closure
#print axioms approach_global
#print axioms realize
end Helmholtz.P1S5Prior
end
