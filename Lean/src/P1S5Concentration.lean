import P1S5Decomposition
import GeTravelAll
import Helmholtz.P1Concentration

/-!
Class C. Lemma 5.9, source/main.tex 3005–3231.
The only geometric existence results used below are the simple
endpoint input of Appendix B.2 and existence of exterior minimizing
rays. The Hölder class, optical distance and both norm gaps are those
of the physical pair.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000


open Helmholtz.P1ChordArea
open Helmholtz.Data (arcPair)
open Helmholtz.Concentration.BTwo.Ge (SimpleEndpoint travel_all)
open Helmholtz.Simple (PaperConcentration)

variable {B m ε β : ℝ} {l : ℕ}

theorem observed_of_limited
    (hs : PaperConcentration arcPair (smallClass l β ε) twoSize (limited B) m) :
    PaperConcentration arcPair (smallClass l β ε) twoSize (observed B) m := by
  intro M hM
  obtain ⟨c,C,r,hc,hC,hr,H⟩ := hs M hM
  refine ⟨c,C,r,hc,hC,hr,?_⟩
  intro h hh hh'
  obtain ⟨p,hp,hb,hz,hx,U,hU,hg⟩ := H h hh hh'
  refine ⟨p,hp,hb,hz,hx,U ∪ canonicalSetᶜ,?_,?_⟩
  · have h0 : arcPair canonicalSetᶜ = 0 := by
      have hm : MeasurableSet canonicalSet :=
        (measurableSet_Ico.prod measurableSet_Ico)
      change volume.restrict canonicalSet canonicalSetᶜ = 0
      rw [Measure.restrict_apply hm.compl,compl_inter_self,measure_empty]
    exact (measure_union_le _ _).trans (by rwa [h0,add_zero])
  intro x h
  have hu : x ∉ U := fun a => h (Or.inl a)
  have he : x ∈ canonicalSet := not_not.mp (fun a => h (Or.inr a))
  simpa only [limited,if_pos he] using hg x hu

theorem concentration_from_rays (hS : SimpleEndpoint)
    (hb : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hrays : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ smallClass l β δ, OuterRays B u.n) :
    PaperConcentration arcPair (smallClass l β ε) twoSize (observed B) ((l:ℝ)+β) := by
  apply observed_of_limited
  apply concentration_of_jets hm
  intro M _
  obtain ⟨δ,hδ,hR⟩ := hrays
  let e := min ε (min δ (admissibleSize B))
  have he' : 0 < e := lt_min he (lt_min hδ (admissibleSize_pos hb))
  have he'' : e ≤ admissibleSize B := (min_le_right _ _).trans (min_le_right _ _)
  have heδ : e ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  obtain ⟨N,hN⟩ := exists_nat_gt M
  let J := N+l+1
  have hJ : M ≤ (J:ℝ)+1 := by
    unfold J
    push_cast
    linarith [(Nat.cast_nonneg (α:=ℝ) l)]
  let r := J+6
  let D := 9*(J+3)+20
  obtain ⟨q,G,U,V,k,C,ρ,hw,hk,hC,hρ,hρ',ht,ht',ho,hf,ha⟩ :=
    actual_media (c:=1/64) (r:=r) (D:=D) (J:=J) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hm hβ hv he'
  obtain ⟨L,hL⟩ := chord_lipschitz
  refine ⟨1/64,k,C,ρ,8*B,r,D,J,Fintype.card Sheet,⟨chartRate B L,chart_nonneg hb L⟩,
    q,G,metric U,metric V,phase U,phase V,by norm_num,hk,hC,hρ,by linarith,
    hJ,hw,ht,ht',travel_all hS ht,travel_all hS ht',?_,?_,?_⟩
  · intro i hi hj j hj'
    obtain ⟨K,hK,hh⟩ := ho i hi hj j hj'
    exact ⟨K,hK,fun h h₀ => hh h ⟨h₀.1,h₀.2.trans_le hρ'⟩⟩
  · exact fun h h₀ => hf h ⟨h₀.1,h₀.2.trans_le hρ'⟩
  intro h hh
  obtain ⟨u,hu,v,hv',hu',hv'',huI,hvI,hU,hV,hE,hT⟩ := ha h hh
  obtain ⟨hun,huf⟩ := small_close hu hl
  obtain ⟨hvn,hvf⟩ := small_close hv' hl
  obtain ⟨A,hA⟩ := decomposition hvI huI hvn hvf hb he'' hL (hR v (small_mono hv' heδ))
  obtain ⟨B',hB'⟩ := decomposition huI hvI hun huf hb he'' hL (hR u (small_mono hu heδ))
  exact ⟨u,small_mono hu (min_le_left _ _),v,small_mono hv' (min_le_left _ _),
    hu',hv'',hU,hV,hE,hT,A,B',hA,hB'⟩

theorem concentration (hS : SimpleEndpoint) (hM : WholePlaneMinima)
    (hb : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    PaperConcentration arcPair (smallClass l β ε) twoSize (observed B) ((l:ℝ)+β) := by
  apply concentration_from_rays hS hb hm hβ hv he
  refine ⟨admissibleSize B,admissibleSize_pos hb,?_⟩
  intro u hu
  obtain ⟨hn,hf⟩ := small_close hu (by exact_mod_cast (by linarith : (2:ℝ) ≤ l))
  exact outer_rays hM hn hf hb le_rfl

#print axioms observed_of_limited
#print axioms concentration_from_rays
#print axioms concentration
end Helmholtz.Concentration.P1S5Geometry
end
