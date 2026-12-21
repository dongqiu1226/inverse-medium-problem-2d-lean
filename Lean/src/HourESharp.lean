import HourELow
import HourBOptics

/-! Section 5.9. Both lower moduli use the same optical construction
as the upper theorem. The profiles are placed in a smaller ball when
necessary. Monotonicity is applied to explicit witnesses, so no
monotonicity of a supremum over an unbounded set is needed. -/
noncomputable section
namespace Helmholtz.Simple
open Set MeasureTheory Filter Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.Simple.Upper
open Helmholtz.P1S5Flow.Perturb (sizeE jacobiCostE jacobiCostE_large capE capE_nn lowE_pair
  two_perturbations)
open Helmholtz.Concentration.P1S5Geometry (small_mono arcDistance observedMeasure
  ChordObservation optical_of_chord lemma_5_9_affine)
open Helmholtz.Concentration.BTwo.Ge (AffineDisk)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
open Helmholtz.HourD (ClassicalFacts Geometry)
open Helmholtz.Optimality.AngularParity.Disk.Wide (all_cuts reverseE)
set_option maxHeartbeats 3500000

variable {l : ℕ} {β ε d D m : ℝ} {H : Radial.Profile} {F : Forward} {S : Set Medium}

/-- Only the comparison pair must belong to the small ball. The optical
construction can live on any smooth subfamily containing that pair. -/
theorem chordE_subset {U : Set Medium} (c : ClassicalFacts H) (hf : Acoustic.ForwardProblem S F)
    (hg : Geometry S) {s : Survey} {o : Observation} {k₀ : ℝ} {r : Defect.Settings s}
    (hp : Approximation H s o S k₀ r)
    (hS : U ⊆ S) (hsm : U ⊆ smallClass l β ε) (hl : 2 ≤ l) (he : jacobiCostE s.b*ε ≤ 1/8) :
    ∃ W : ℝ, 0 < W ∧ ChordObservation s.b U F W := by
  obtain ⟨M,C,hM,hC,hcut⟩ := all_cuts c hg
  obtain ⟨A,hA,hrev⟩ := reverseE c s hf hM
  let v := r.volume hC hM
  let K := max 1 k₀
  let W := max 1 (max (2*capE M C K*K) (Real.sqrt (A*opticalE_sq v o)))
  refine ⟨W,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro u huT w hwT k hk
  have hu := hsm huT
  have hw := hsm hwT
  have hk' := zero_lt_one.trans_le hk
  obtain ⟨hu',hd,hr⟩ := hcut u (hS huT)
  obtain ⟨hw',hd',ht⟩ := hcut w (hS hwT)
  obtain ⟨R,hR⟩ := hr k hk
  obtain ⟨T,hT⟩ := ht k hk
  let Z := Real.sqrt (clippedEnergy (observedMeasure s.b) (arcDistance s.b) u w k) +
    max (twoSize u) (twoSize w) + k⁻¹
  have hz : k⁻¹ ≤ Z := le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _)
    ((sizeE hu hl).1.sign.trans (le_max_left _ _)))
  have hz' := (inv_pos.mpr hk').le.trans hz
  change mismatch F u w k ≤ W*Z
  rcases le_total k K with hkK|hKk
  · have hK := hk'.trans_le hkK
    have ht' := capE_nn hM hC hK.le
    exact (lowE_pair c hf hM hC hk' hkK (hS huT) (hS hwT) hu' hw' hd hd' hR hT).trans
      (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hz
        (inv_pos.mpr hk').le (zero_le_one.trans (le_max_left _ _)))
  obtain ⟨hs,common,hpatch⟩ := hp k (le_of_max_le_right hKk)
  obtain ⟨p,ha,_,hb⟩ := hpatch u (hS huT)
  obtain ⟨q,ha',_,hb'⟩ := hpatch w (hS hwT)
  have hc := Defect.correction c hk hC hM hR hu'.2.1 hs (hS huT) ha
  have hc' := Defect.correction c hk hC hM hT hw'.2.1 hs (hS hwT) ha'
  have henergy := pointEnergyE (BoundarySettingsE.expansion hk (hb v rfl) hc)
    (BoundarySettingsE.expansion hk (hb' v rfl) hc') hk' hu hw hl he
  have hsq : mismatch F u w k ^ 2 ≤ A*(opticalE_sq v o * Z^2) :=
    (hrev o k hk hs u (hS huT) w (hS hwT) hu' hw' hd hd' R T hR.cut hT.cut).trans
      (mul_le_mul_of_nonneg_left henergy hA.le)
  have hupper : mismatch F u w k ≤ Real.sqrt (A*opticalE_sq v o)*Z := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hz')
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hA.le (opticalE_sq_nn _ _)),mul_assoc]
    exact hsq
  exact hupper.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) hz')

theorem chordE_restrict (c : ClassicalFacts H) (hf : Acoustic.ForwardProblem S F)
    (hg : Geometry S) {s : Survey} {o : Observation} {k₀ : ℝ} {r : Defect.Settings s}
    (hp : Approximation H s o S k₀ r)
    (hS : smallClass l β ε ⊆ S) (hl : 2 ≤ l) (he : jacobiCostE s.b*ε ≤ 1/8) :
    ∃ W : ℝ, 0 < W ∧ ChordObservation s.b (smallClass l β ε) F W :=
  chordE_subset c hf hg hp hS (fun _ hu => hu) hl he

theorem Sample.enlargeE {S T : Set Medium} {J : Medium → Medium → ℝ}
    {K δ L : ℝ} (h : Sample S F J K δ L) (hs : S ⊆ T) : Sample T F J K δ L := by
  obtain ⟨u,hu,v,hv,hb,he⟩ := h
  exact ⟨u,hs hu,v,hs hv,hb,he⟩

theorem LowerSamples.enlargeE {S T : Set Medium} {J : Medium → Medium → ℝ}
    {m p q K δ a : ℝ} (h : LowerSamples S F J m p q K δ a) (hs : S ⊆ T) :
    LowerSamples T F J m p q K δ a :=
  ⟨h.first.enlargeE hs,h.second.enlargeE hs,h.tail.enlargeE hs⟩

theorem sharpE_physical (c : ClassicalFacts H)
    (hf : Acoustic.ForwardProblem (smallClass l β ε) F)
    (hg : Geometry (smallClass l β ε))
    (hopt : OpticalConstruction H (smallClass l β ε) m)
    {p : Parameters m}
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hD : 0 < D) (hd : 0 < d)
    (hi : PaperInput (smallClass l β ε) F m p) (ha : AffineDisk) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      PaperOptimal (smallClass l β ε) F energyError K δ D m (c₀/3) p.bandCost p.A
        ((δ/K)^(m/(m+1/2)) + δ^(m+1/2)) ∧
      PaperOptimal (smallClass l β ε) F uniformError K δ D m (c₀/3) p.bandCost p.A
        ((δ/K)^(m/(m+3/2)) + δ^m) := by
  subst m
  obtain ⟨s,o,k₀,r,_,_,hp,_⟩ := hopt
  have hB := (s.hd.trans s.hb).le
  have hJ := zero_lt_one.trans_le (jacobiCostE_large hB)
  let e := min ε ((1/8)/jacobiCostE s.b)
  have he' : 0 < e := lt_min he (by positivity)
  have hsmall : jacobiCostE s.b*e ≤ 1/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp (min_le_right _ _)
  have hsub : smallClass l β e ⊆ smallClass l β ε :=
    fun _ ht => small_mono ht (min_le_left _ _)
  have hl : 2 ≤ l := by
    have hl' : (2:ℝ) ≤ l := by linarith [p.hm]
    exact_mod_cast hl'
  have hf' : Acoustic.ForwardProblem (smallClass l β e) F :=
    fun u hu => hf u (hsub hu)
  obtain ⟨W,hW,hchord⟩ := chordE_restrict c hf hg hp hsub hl hsmall
  letI : IsFiniteMeasure (boundaryMeasure s.b) := boundary_finite s.b
  have htail := physical_tail_small c hf' p.hm hb hv he'
  have hpert := two_perturbations (D:=D) p.hm hb hv he' hd
    (perturbationsE_of_chord c hf' p.hm hb hv he' hB hW hchord)
  have hconc := lemma_5_9_affine ha hB p.hm hb hv he'
  have hopen := optical_of_chord (zero_lt_one.trans_le hB) hW.le hchord
  obtain ⟨c₀,hc,hs⟩ := all_samples p.hm hd hD htail supportCost_pos
    (fun u _ v _ => energy_le_uniform u v) hW hopen hconc hpert
  have hsharp := Moduli.sharp hi hD hd hc (by
    filter_upwards [hs] with K hK
    intro δ hδ hδ'
    obtain ⟨h₁,h₂⟩ := hK δ hδ hδ'
    exact ⟨h₁.enlargeE hsub,h₂.enlargeE hsub⟩)
  refine ⟨c₀,hc,?_⟩
  filter_upwards [hsharp,eventually_ge_atTop (2:ℝ)] with K hK h₂
  intro δ hδ hδ'
  have hk : 0 < K := by linarith
  have hpos : 0 < (l:ℝ)+β := by positivity
  have heq {k : ℝ} (ht : k ∈ Helmholtz.Data.band K) := omega_band_le_single p.hm hb hv he F hδ.le ht
  obtain ⟨hx,hy⟩ := hK δ hδ hδ'
  exact ⟨paper_of_optimal hpos hD h₂ hδ (by positivity) (by positivity) hx
      (fun _ ht => (heq ht).1),
    paper_of_optimal hpos hD h₂ hδ (by positivity) (by positivity) hy
      (fun _ ht => (heq ht).2)⟩

end Helmholtz.Simple
end
