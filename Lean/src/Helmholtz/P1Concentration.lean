import Helmholtz.P1Exterior
import Helmholtz.P1WindowTransfer
import Helmholtz.SimplePaper

/-!
Class C. Lemma 5.9, source/main.tex 3005–3231.
Connect the estimates to the actual PaperConcentration used downstream.
Still conditional on the phase construction, the geometric decomposition
and the two applications of Lemma B.2. Neither norm gap, exceptional
measure, stationary coefficient comparison, nor travel-time discrepancy
is an input.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open Helmholtz.Concentration Helmholtz.P1Stretch Set MeasureTheory
open Helmholtz.Data (arcPair Medium)
open scoped ENNReal NNReal
set_option maxHeartbeats 1700000

theorem concentration_of_jets {S : Set Medium} {C₂ : Medium → ℝ}
    {τ : Medium → Pair → ℝ} {m : ℝ} (hm : 5 ≤ m)
    (build : ∀ M : ℝ, 0 < M →
      ∃ (c k C ρ T : ℝ) (r D J N : ℕ) (L : ℝ≥0)
        (q : Plane → ℝ) (G : Plane → ℂ) (μ ν : ℝ → MetricJet) (Φ Ψ : ℝ → PhaseJet),
      c < 1/32 ∧ 0 < k ∧ 0 < C ∧ 0 < ρ ∧ 0 ≤ T ∧ M ≤ (J:ℝ)+1 ∧
      AreaWitness c r D q G ∧
      TravelInput J m μ Φ ∧ TravelInput J m ν Ψ ∧
      TravelConclusion J μ Φ ∧ TravelConclusion J ν Ψ ∧
      Oblique J (tsupport (lineIntegral q)) ρ (m-5/2) Φ Ψ ∧
      Flat J (tsupport (lineIntegral q)) ρ Φ Ψ ∧
      ∀ h ∈ Ioo 0 ρ, ∃ u ∈ S, ∃ v ∈ S,
        u.n = corrected q m k h (J-1) (μ h) ∧ v.n = corrected q m (-k) h (J-1) (ν h) ∧
        tailBound m C h (J-1) (μ h) ∧ tailBound m C h (J-1) (ν h) ∧
        ExteriorJets c C h J (μ h) (ν h) ∧
        max (C₂ u) (C₂ v) ≤ C*h^(m-2) ∧
        ∃ A B : Charts N L,
          Decomposition A u v (τ u) (τ v) (innerAt J (μ h)) (innerAt J (ν h)) T ∧
          Decomposition B v u (τ v) (τ u) (innerAt J (ν h)) (innerAt J (μ h)) T) :
    Helmholtz.Simple.PaperConcentration arcPair S C₂ τ m := by
  intro M hM
  obtain ⟨c,k,C,ρ,T,r,D,J,N,L,q,G,μ,ν,Φ,Ψ,hc,hk,hC,hρ,hT,hJ,
    hw,ht,ht',hb,hb',ho,hf,hu⟩ := build M hM
  obtain ⟨a,t,ha,ht₀,hsize⟩ := corrected_sizes hc hw hm hk hC.le (J-1)
  obtain ⟨s,hs,hout⟩ := exterior_sqrt (k := k) (J := J) hc hw hm hC.le
  obtain ⟨P,p,hP,hp,hp₁,hseries⟩ := pair_series hρ (by linarith : 0 ≤ m-5/2) ht ht' hb hb' ho hf
  let F := tsupport (lineIntegral q)
  let R := (N:ℝ)*16*(L:ℝ)^2*volume.real F
  let Q := ((J:ℝ)+4)*(P+2*(2*J*C)*T)
  have hR : 0 ≤ R := by unfold R; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨a,C+R+Q,min (min ρ p) (min s t),ha,by positivity,by positivity,?_⟩
  intro h hh h₀
  obtain ⟨⟨hr,hp'⟩,hs',ht'⟩ := (show (h < ρ ∧ h < p) ∧ h < s ∧ h < t by
    simpa only [lt_min_iff] using h₀)
  obtain ⟨u,hus,v,hvs,heu,hev,hμ,hν,hj,hbound,A,B,hA,hB⟩ := hu h ⟨hh,hr⟩
  obtain ⟨hZ,hX⟩ := hsize h hh ht' u v (μ h) (ν h) heu hev hμ hν
  have he := hout h ⟨hh,hs'⟩ u v (μ h) (ν h) heu hev hμ hν hj
  have hF : MeasurableSet F := (isClosed_tsupport _).measurableSet
  obtain ⟨U,hU,hgap⟩ := arc_transfer hF hw.2.2.2.2.1 hJ hh (hp'.le.trans hp₁)
    hP.le hT (by positivity : 0 ≤ 2*J*C) (hseries h ⟨hh,hp'⟩) he hA hB
  refine ⟨(u,v),⟨hus,hvs⟩,hbound.trans (mul_le_mul_of_nonneg_right
    (show C ≤ C+R+Q by linarith) (by positivity)),hZ,hX,U,?_,?_⟩
  · exact hU.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (show R ≤ C+R+Q by linarith) (sq_nonneg _)))
  intro x hx
  exact (hgap x hx).trans (mul_le_mul_of_nonneg_right (show Q ≤ C+R+Q by linarith) (by positivity))

#print axioms concentration_of_jets
end Helmholtz.P1ChordArea
end
