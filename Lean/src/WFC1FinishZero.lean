import WFC1FinishLeft
import Helmholtz.P1S6CutCover

/-! Recover the chapter 6 operator estimates at the real frequency
windows. The cutoff is fixed by the output support, before any
application to a particular source. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol

variable {M : Model ℂ} {J : ℕ} {f : Window J → Full}
    {T U : Operators J Directions X} {A : Op ℂ LocalOp}

theorem OrdinaryLeft.masked (L : OrdinaryLeft) (bg : M.Background) (h : CompactFamily M f T) :
    OrderZero M 0 T ∧ ∀ g : Window J → Full, (∀ w, Reads w (T w) (g w)) →
      ∀ t : Track J, SmallOn t (fun w y => evaluate (g w) y - evaluate (f w) y) univ := by
  have hd := order_support bg
  obtain ⟨c,d,H⟩ := L.mask _ hd (mask_one hd)
  choose a ha hc he using fun w : Window J =>
    H w.k⁻¹ (inv_pos.mpr w.kpos) (inv_le_one_of_one_le₀ (window_k w)) (f w) (T w)
      (h.1 w) (h.2.2 w)
  refine ⟨order_of_data (controlled_size h.2.1 hc) ha,?_⟩
  intro g hg
  have eq : a = g := funext fun w => reads_unique (w:=w) (ha w).reads (hg w)
  subst g
  exact controlled_error h.2.1 he

theorem OrdinaryLeft.composed (L : OrdinaryLeft) (bg : M.Background)
    (h : OrderZero M 0 T) (k : OrderZero M 0 U) :
    OrderZero M 0 (fun w => (T w).comp (U w)) := by
  obtain ⟨c,H⟩ := L.product _ (order_support bg)
  obtain ⟨f,hf,hT⟩ := order_data h
  obtain ⟨g,hg,hU⟩ := order_data k
  choose a ha hc using fun w : Window J =>
    H w.k⁻¹ (inv_pos.mpr w.kpos) (inv_le_one_of_one_le₀ (window_k w))
      (T w) (U w) (f w) (g w) (hT w) (hU w)
  exact order_of_data (joint_size hf hg hc) ha

theorem OrdinaryLeft.responses (L : OrdinaryLeft) (bg : M.Background)
    (h : CompactFamily M f T) :
    ∃ U : Operators J Directions X, OrderZero M 0 U ∧
      ∀ w : Window J, ∀ x g : X, Graph M w.k⁻¹ x g →
      Graph M w.k⁻¹ (T w x) (T w g + w.k⁻¹ • U w x) := by
  obtain ⟨c,H⟩ := L.commutator _ (order_support bg) M
  choose U a ha hc he using fun w : Window J =>
    H w.k⁻¹ (inv_pos.mpr w.kpos) (inv_le_one_of_one_le₀ (window_k w)) (f w) (T w)
      (h.1 w) (h.2.2 w)
  exact ⟨U,order_of_data (controlled_size h.2.1 hc) ha,he⟩

theorem OrdinaryLeft.no_output (L : OrdinaryLeft) (localLaw : LeftLocal A)
    (loc : Localization A) (bg : M.Background) (h : OrderZero M 0 T)
    (g : Window J → Full) (hr : ∀ w, Reads w (T w) (g w)) (t : Track J)
    (v : ℕ → X) (hv : Moderate t.h v) (ht : Tail t.h v)
    (hgap : ∀ x ∈ WF A t.h v, x.1 ∈ tsupport M.χ →
        ∃ V ∈ 𝓝 x, SmallOn t (fun w => evaluate (g w)) V) :
    Negligible t.h (fun i => T (t.pt i) (v i)) := by
  let y := fun i => T (t.pt i) (v i)
  obtain ⟨a,ha,hT⟩ := order_data h
  have hm : Moderate t.h y := L.growth bg h t hv
  have ht' : ∀ z : ℂ, ‖z‖ < 4 → RigidStrip.Surface.TightAt t.h y z :=
    localLaw.infinity _ (order_support bg) _ t.smallScale
      (fun i => T (t.pt i)) _ (along_track ha t) (fun i => hT _) v hv ht
  have hw : ∀ x ∈ WF A t.h y, x.1 ∉ Metric.ball (0:ℂ) 4 := by
    intro x hx h4
    have h₄ : ‖x.1‖ < 4 := by simpa [Metric.mem_ball] using h4
    obtain ⟨hbase,hx',hnot⟩ := localLaw.readback bg h g hr t v hv x hx h₄
    exact hnot (hgap x hx' hbase)
  -- The radius in the L² tail may depend on the base point. First
  -- localize the missing finite frequencies, then cover the support.
  have cap : Captured t.h y (tsupport M.χ) := by
    apply capture_compact M.cc.isCompact
    intro z hz
    have h₄ : ‖z‖ < 4 := by linarith [(bg.inside z hz).1]
    refine RigidStrip.Surface.TightAt.quiet t.mesh.pos t.anti t.mesh.zero loc hm h₄
      (ht' z h₄) ?_
    intro ξ hξ
    exact hw (z,ξ) hξ (by simpa [Metric.mem_ball] using h₄)
  obtain ⟨φ,hφ,hquiet⟩ := cap
  have he (i) : Cone.spatial φ (y i) = y i :=
    (hT (t.pt i)).fixed_by (t.mesh.pos i) hφ _
  simp_rw [he] at hquiet
  exact hquiet

theorem global_laws (cv : CalderonVaillancourt) (L : OrdinaryLeft)
    (lo : LeftLocal A) (loc : Localization A) : GlobalLaws A where
  cv := cv
  support := by
    intro M bg J f T h t v hv
    obtain ⟨hT,_⟩ := L.masked bg h
    obtain ⟨g,_,hg⟩ := order_data hT
    refine ⟨lo.compact _ (order_support bg) _ t.smallScale (fun i => T (t.pt i))
      _ (along_track h.2.1 t) (fun i => h.1 _) (fun i => h.2.2 _) v hv,?_⟩
    intro x hx hw
    obtain ⟨hd,hv',_⟩ := lo.readback bg hT g (fun w => (hg w).reads) t v hv x hw (by linarith)
    exact ⟨hd,hv'⟩
  symbolic := by
    intro M bg J f T h
    exact L.masked bg h
  compose := by
    intro M bg J T U h k
    exact L.composed bg h k
  negligible := by
    intro M bg J T h g hg t v hv ht hgap
    exact L.no_output lo loc bg h g hg t v hv ht hgap
  differential := by
    intro M bg J f T h
    exact L.responses bg h

#print axioms OrdinaryLeft.masked
#print axioms OrdinaryLeft.composed
#print axioms OrdinaryLeft.responses
#print axioms OrdinaryLeft.no_output
#print axioms global_laws
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
