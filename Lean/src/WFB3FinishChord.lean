import WFB3FinishSize
import HourESharp

/-! Recover the chord comparison on the rough class from one common
optical construction for the approximating class. The radius is reduced
only for the lower witnesses and only after fixing the survey. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter
open scoped Topology
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.P1S5Flow.Perturb (jacobiCostE jacobiCostE_large)
open Helmholtz.HourD (ClassicalFacts Geometry)
open Helmholtz.Simple.Upper (OpticalConstruction)
open Helmholtz.Concentration.P1S5Geometry (ChordObservation arcDistance observedMeasure small_mono)
open Smoothing (Approx)
set_option maxHeartbeats 2200000

variable {F G : Forward} {S U : Set Medium} {a : Medium} {u : ℕ → Medium}
  {l : ℕ} {B W k β e ε m : ℝ} {H : Radial.Profile}

theorem fixed_data (c : ClassicalFacts H) (s : Geometry S) (t : Geometry U)
    (f : Acoustic.ForwardProblem S F) (g : Acoustic.ForwardProblem U G)
    (ha : a ∈ S) (hu : ∀ i, u i ∈ U)
    (h : Tendsto (fun i => (u i).linf) atTop (𝓝 a.linf)) (hk : 1 ≤ k) :
    Tendsto (fun i => G (u i) k) atTop (𝓝 (F a k)) := by
  have hK : 2 ≤ 2*k := by linarith
  have hx : k ∈ Data.band (2*k) := ⟨by linarith,by linarith⟩
  obtain ⟨L,hL,hl⟩ := total_bound c t hK
  obtain ⟨D,hD,hd⟩ := total_bound c s hK
  have ht : Tendsto (fun i => bandCost (2*k) L D * uniformError (u i) a) atTop (𝓝 0) := by
    simpa only [uniformError,sub_self,norm_zero,mul_zero] using
      ((h.sub_const a.linf).norm.const_mul (bandCost (2*k) L D))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun i => compare_patterns c g f hK hl hd hL hD (hu i) ha hx) ht)

theorem chord_limit (c : ClassicalFacts H) (s : Geometry S) (t : Geometry U)
    (f : Acoustic.ForwardProblem S F) (g : Acoustic.ForwardProblem U G)
    (hs : smallClass l β e ⊆ S) (hl : 2 ≤ l) (he : e ≤ 1/2) (hB : 0 < B)
    (p : Approx (smallClass l β e) (U ∩ smallClass l β e))
    (h : ChordObservation B (U ∩ smallClass l β e) G W) :
    ChordObservation B (smallClass l β e) F W := by
  intro a ha b hb k hk
  obtain ⟨u,hu,_,hj,hd⟩ := p a ha
  obtain ⟨v,hv,_,hj',hd'⟩ := p b hb
  have hu' := fun i => (hu i).2
  have hv' := fun i => (hv i).2
  have ha' := fixed_data c s t f g (hs ha) (fun i => (hu i).1) hj hk
  have hb' := fixed_data c s t f g (hs hb) (fun i => (hv i).1) hj' hk
  have h₁ := arc_limit hl he hB ha hu' hj
  have h₂ := arc_limit hl he hB hb hv' hj'
  have hr := clipped_limit hB (zero_le_one.trans hk) h₁ h₂
  have ht := (two_limit hl ha hu' hd).max (two_limit hl hb hv' hd')
  exact le_of_tendsto_of_tendsto (ha'.sub hb').norm
    (((hr.sqrt.add ht).add_const k⁻¹).const_mul W)
    (Eventually.of_forall (fun i => h _ (hu i) _ (hv i) k hk))

theorem choose_chord (c : ClassicalFacts H) (s : Geometry (smallClass l β ε)) (t : Geometry U)
    (f : Acoustic.ForwardProblem (smallClass l β ε) F) (g : Acoustic.ForwardProblem U G)
    (hl : 2 ≤ l) (he : 0 < ε) (hopt : OpticalConstruction H U m)
    (p : ∀ e, 0 < e → e ≤ ε → Approx (smallClass l β e) (U ∩ smallClass l β e)) :
    ∃ e B W : ℝ, 0 < e ∧ e ≤ ε ∧ 1 ≤ B ∧ 0 < W ∧
      ChordObservation B (smallClass l β e) F W := by
  obtain ⟨v,o,k₀,r,_,_,hpatch,_⟩ := hopt
  have hB := (v.hd.trans v.hb).le
  have hJ := zero_lt_one.trans_le (jacobiCostE_large hB)
  let e := min ε (min (1/2) ((1/8)/jacobiCostE v.b))
  have he' : 0 < e := by unfold e; positivity
  have hs : e ≤ ε := min_le_left _ _
  have hr : e ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hj : jacobiCostE v.b * e ≤ 1/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨W,hW,hw⟩ := chordE_subset (U:=U ∩ smallClass l β e) c g t hpatch
    inter_subset_left inter_subset_right hl hj
  exact ⟨e,v.b,W,he',hs,hB,hW,chord_limit c s t f g (fun _ h => small_mono h hs)
    hl hr (zero_lt_one.trans_le hB) (p e he' hs) hw⟩

#print axioms choose_chord
end Helmholtz.Simple.Diff.Regularization
end
