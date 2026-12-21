import P1S5AmplitudeChoice
import Helmholtz.P1S5PhysicalClass

/-!
Class C. Lemma 5.9, source/main.tex 3118–3129, 3171–3218.
The pair belongs to one prescribed small Hölder ball, with a single
amplitude for every sufficiently small h. All geometric phases use
the same physical metrics on the inner disk.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.P1Stretch Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
set_option maxHeartbeats 1300000


open Helmholtz.Data (Medium)
open Helmholtz.P1ChordArea

variable {J l D r : ℕ} {c κ h m β ε A : ℝ} {P : Plane → ℝ} {μ : ℝ → MetricJet}

def innerAgreement (J : ℕ) (μ : MetricJet) (u : Medium) :=
  ∀ z ∈ closedBall (0:Plane) (1/3), u.n z = metricValue μ J z 1

theorem corrected_inner (hu : 0 < J) (h0 : ∀ z, μ h 0 z = 1)
    (h1 : ∀ z : Plane, ‖z‖ < 1 → μ h 1 z = profileOne P κ m h z)
    {u : Medium} (hn : u.n = corrected P m κ h (J-1) (μ h)) :
    innerAgreement J (μ h) u := by
  intro z hz
  have hz' : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by norm_num)
  have hx : localCut z = 1 := localCut.one_of_mem_closedBall hz
  rw [hn,corrected,hx,one_mul,metricValue,Finset.sum_range_succ',h0]
  rw [show Finset.range J = Finset.range (J-1+1) by congr 1;omega]
  rw [Finset.sum_range_succ',h1 _ hz']
  simp only [profileOne,stretch,one_pow,one_mul]
  ring

theorem actual_media
    (hc : 0 < c) (hc' : c < 1/32) (hr : 6 ≤ r) (hr' : J+3 ≤ r)
    (hD : max 20 (r+8) ≤ D) (hj : 0 < J) (hd : 9*(J+3)+10 ≤ D)
    (hl : l ≤ J) (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    let m := (l:ℝ)+β
    ∃ (P : Plane → ℝ) (G : Plane → ℂ) (U V : ListField) (κ K ρ : ℝ),
      AreaWitness c r D P G ∧ 0 < κ ∧ 0 < K ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      TravelInput J m (metric U) (phase U) ∧ TravelInput J m (metric V) (phase V) ∧
      Oblique J (tsupport (lineIntegral P)) 1 (m-5/2) (phase U) (phase V) ∧
      Flat J (tsupport (lineIntegral P)) 1 (phase U) (phase V) ∧
      ∀ h ∈ Ioo 0 ρ, ∃ u ∈ smallClass l β ε, ∃ v ∈ smallClass l β ε,
        u.n = corrected P m κ h (J-1) (metric U h) ∧
        v.n = corrected P m (-κ) h (J-1) (metric V h) ∧
        innerAgreement J (metric U h) u ∧ innerAgreement J (metric V h) v ∧
        tailBound m K h (J-1) (metric U h) ∧ tailBound m K h (J-1) (metric V h) ∧
        ExteriorJets c K h J (metric U h) (metric V h) ∧
        max (twoSize u) (twoSize v) ≤ K*h^(m-2) := by
  let m := (l:ℝ)+β
  let A := min (1/2) (ε/((l:ℝ)+3))
  have hA : 0 < A := by unfold A; positivity
  have hA' : A ≤ 1/2 := min_le_left _ _
  have ha : ((l:ℝ)+3)*A ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hl' : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  obtain ⟨P,G,hw,hp⟩ := actual_prepared hc hc' hr hr' hD hj hd (N:=l+1) (by omega) hm
  obtain ⟨κ,hκ,hs⟩ := amplitude_choice hw.2.1 hw.2.2.1 (N:=l+1) (by omega) hA m
  obtain ⟨U,V,hu,hv',h1,ho,hf,⟨R,hR,he'⟩,hU,hV⟩ := hp κ
  obtain ⟨s,hs',hs₁,hu'⟩ := hU.small_cut hm hA
  obtain ⟨t,ht,ht₁,hv''⟩ := hV.small_cut hm hA
  let K := R + 3*A
  have hK : 0 < K := by unfold K; positivity
  refine ⟨P,G,U,V,κ,K,min s t,hw,hκ,hK,by positivity,(min_le_left _ _).trans hs₁,
    hu,hv',ho,hf,?_⟩
  intro h hh
  obtain ⟨hh₁,hh₂⟩ := lt_min_iff.mp hh.2
  have h₀ : h ∈ Ioc 0 1 := ⟨hh.1,hh₁.le.trans hs₁⟩
  obtain ⟨h₁,h₂⟩ := corrected_scale (hs κ (abs_of_pos hκ).le h h₀) (hu' h ⟨hh.1,hh₁⟩) hh.1
  obtain ⟨h₃,h₄⟩ := corrected_scale (hs (-κ) (by rw [abs_neg,abs_of_pos hκ]) h h₀)
    (hv'' h ⟨hh.1,hh₂⟩) hh.1
  obtain ⟨u,hus,hue,hb₁⟩ := h₁.medium h₂ hA.le hA' ha hh.1 h₀.2 hb hv hl'
  obtain ⟨v,hvs,hve,hb₂⟩ := h₃.medium h₄ hA.le hA' ha hh.1 h₀.2 hb hv hl'
  obtain ⟨huT,hvT,hE⟩ := he' K (by unfold K;linarith) h h₀
  refine ⟨u,hus,v,hvs,hue,hve,
    corrected_inner hj (metric_base U h) (fun z hz => (h1 h h₀ z hz).1) hue,
    corrected_inner hj (metric_base V h) ?_ hve,huT,hvT,hE,?_⟩
  · intro z hz
    rw [(h1 h h₀ z hz).2]
    unfold profileOne
    ring
  have hh' := hh.1
  exact (max_le hb₁ hb₂).trans (mul_le_mul_of_nonneg_right
    (by unfold K;linarith) (by positivity))

#print axioms corrected_inner
#print axioms actual_media
end Helmholtz.P1S5Flow
end
