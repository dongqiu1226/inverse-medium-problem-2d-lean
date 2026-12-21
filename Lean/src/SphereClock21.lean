import ChartTransfer

/-! Convert a positive nonuniform clock into physical wave time.
Only continuity is used at the two endpoints. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
set_option maxHeartbeats 2000000

private theorem compact_clock {I J : Set ℝ} {t : ℝ → ℝ}
    (hc : IsCompact I) (ht : ContinuousOn t I) (hi : InjOn t I) (he : t '' I = J) :
    ∃ g : ℝ → ℝ, ContinuousOn g J ∧ MapsTo g J I ∧
      (∀ s ∈ J, t (g s) = s) ∧ (∀ r ∈ I, g (t r) = r) := by
  have ex (s : ℝ) : ∃ r, s ∈ J → r ∈ I ∧ t r = s := by
    by_cases h : s ∈ J
    · obtain ⟨r,hr,hr'⟩ := (show s ∈ t '' I by rw [he]; exact h)
      exact ⟨r,fun _ => ⟨hr,hr'⟩⟩
    exact ⟨0,fun hp => (h hp).elim⟩
  choose g hg using ex
  have eq (r : ℝ) (hr : r ∈ I) : g (t r) = r := by
    have h := hg (t r) (by rw [← he]; exact mem_image_of_mem _ hr)
    exact hi h.1 hr h.2
  refine ⟨g,?_,fun s hs => (hg s hs).1,fun s hs => (hg s hs).2,eq⟩
  intro s hs U hU
  obtain ⟨V,hsub,ho,hv⟩ := mem_nhds_iff.mp hU
  have hcompact : IsCompact (I ∩ Vᶜ) := hc.inter_right ho.isClosed_compl
  have closed := (hcompact.image_of_continuousOn (ht.mono inter_subset_left)).isClosed
  have out : s ∉ t '' (I ∩ Vᶜ) := by
    rintro ⟨r,⟨hr,hv'⟩,rfl⟩
    exact hv' ((eq r hr) ▸ hv)
  change g ⁻¹' U ∈ 𝓝[J] s
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (closed.isOpen_compl.mem_nhds out)] with y hy hy'
  apply hsub
  by_contra h
  exact hy' ⟨g y,⟨(hg y hy).1,h⟩,(hg y hy).2⟩

variable {M : Model ℂ} {a T : ℝ} {x : PhasePt} {V : Set PhasePt}

def UnitTrace (M : Model ℂ) (a T : ℝ) (x : PhasePt) (V : Set PhasePt) :=
  ∃ Y : ℝ → PhasePt, Y 0 = x ∧ ContinuousOn Y (Icc 0 T) ∧
    MapsTo Y (Icc 0 T) V ∧ (∀ s ∈ Icc 0 T, 0 < radialNorm M (Y s)) ∧
    ∀ s ∈ Ioo 0 T,
      HasDerivAt (fun u => (Y u).1) (backBase M a (Y s)) s ∧
      HasDerivAt (fun u => (Y u).2) (backFiber M a (Y s)) s

theorem Trace.in_wave_time (h : Trace M a T x V) : UnitTrace M a T x V := by
  obtain ⟨b,X,t,hb,hx,h0,_,hi,he,_,hv,hd⟩ := h
  have ht : ContinuousOn t (Icc 0 b) := by
    intro r hr
    obtain ⟨c,_,hc,_⟩ := (hd r hr).2.2
    exact hc.continuousAt.continuousWithinAt
  have hX : ContinuousOn X (Icc 0 b) := by
    intro r hr
    obtain ⟨c,_,_,h₁,h₂⟩ := (hd r hr).2.2
    exact (h₁.continuousAt.prodMk h₂.continuousAt).continuousWithinAt
  obtain ⟨g,hg,hm,hg₁,hg₂⟩ := compact_clock isCompact_Icc ht hi.injOn he
  have eg : g 0 = 0 := by simpa only [h0] using hg₂ 0 (left_mem_Icc.mpr hb.le)
  refine ⟨X ∘ g,by rw [Function.comp_apply,eg,hx],hX.comp hg hm,
    fun s hs => hv (mem_image_of_mem _ (hm hs)),fun s hs => (hd _ (hm hs)).2.1,?_⟩
  intro s hs
  have hn : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hc := hg.continuousAt hn
  obtain ⟨c,hc',ht',h₁,h₂⟩ := (hd _ (hm (Ioo_subset_Icc_self hs))).2.2
  have hinv := HasDerivAt.of_local_left_inverse hc ht' hc'.ne'
    (Eventually.mono hn fun y hy => hg₁ y hy)
  constructor
  · simpa only [Function.comp_def,inv_smul_smul₀ hc'.ne'] using h₁.scomp s hinv
  simpa only [Function.comp_def,inv_smul_smul₀ hc'.ne'] using h₂.scomp s hinv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : SphereChart E} {Ψ : MicrolocalClass E} {D : Set ℂ}

/-- The usual wave group transport, parametrized by its own time. -/
def WaveTransport (S : SphereChart E) (M : Model ℂ) (a : ℝ) (D : Set ℂ)
    (Ψ : MicrolocalClass E) :=
  ∀ T : ℝ, 0 < T → ∀ Q, Ψ.admissible Q → ∀ V, IsOpen V → V ⊆ phaseOpen M D →
    (∀ x ∈ Ψ.support Q, UnitTrace M a T x V) →
      ∀ σ : ℕ → Icc 0 T, Ψ.admissible (transported S σ Q) ∧ Ψ.support (transported S σ Q) ⊆ V

theorem conjugation_of_wave_time (conf : ∀ Q, Ψ.admissible Q → Ψ.support Q ⊆ phaseOpen M D)
    (h : WaveTransport S M a D Ψ) : Conjugation S M a D Ψ := by
  refine ⟨conf,?_⟩
  intro T hT Q hQ V ho hv ht
  exact h T hT Q hQ V ho hv (fun x hx => (ht x hx).in_wave_time)

#print axioms Trace.in_wave_time
#print axioms conjugation_of_wave_time
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
