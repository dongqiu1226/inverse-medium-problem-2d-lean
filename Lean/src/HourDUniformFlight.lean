import HourDFlight

/-! The departure time is chosen before the value of h and before
the medium in the h-dependent class. This permits a different
coefficient for every term of a contradicting sequence. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
namespace Helmholtz.HourD.Flight

abbrev ClassAt := ℝ → Set (Plane → ℝ)

def compactEscape (G : ClassAt) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝[>] 0) →
    ∀ g : ℕ → Plane → ℝ, (∀ i, g i ∈ G (s i)) →
      ∃ (φ : ℕ → ℕ) (m : Plane → ℝ) (D : ℝ), StrictMono φ ∧
        convergesC1 (g ∘ φ) m ∧ Bounds m D ∧ ContDiff ℝ 1 m ∧
        Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m

def departed (C R a b T : ℝ) (m : Plane → ℝ) : Prop :=
  Bounds m C → ContDiff ℝ 1 m → flatOutside m R →
    ∀ z : ℝ → Plane × Plane, actual m z → level m (z 0) ∈ Icc a b →
      ‖(z 0).1‖ ≤ R → ∀ t : ℝ, T ≤ t → R < ‖(z t).1‖

variable {G : ClassAt} {a b C R : ℝ}

theorem uniform_departure (hg : compactEscape G) (hc : 0 < C)
    (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ m ∈ G h, departed C R a b T m := by
  suffices ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ h ∈ Ioc (0:ℝ) δ, ∀ m ∈ G h,
      departed C R a b (N+1) m by
    obtain ⟨N,δ,hδ,h⟩ := this
    refine ⟨N+1,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hδ)] with s hs ht using h s ⟨hs,(le_of_lt ht)⟩
  by_contra! h
  let r (i : ℕ) := 1/((i:ℝ)+1)
  have bad (i : ℕ) := h i (r i) (by unfold r; positivity)
  unfold departed at bad
  push Not at bad
  choose s hs m hm hB hd hf z hz he hx t ht ht' using bad
  have hlim : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => (hs i).1⟩
    exact squeeze_zero (fun i => (hs i).1.le) (fun i => (hs i).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,u,D,hφ,hc',hb',hd',hn⟩ := hg s hlim m hm
  obtain ⟨E,hE,τ,hτ,hτ'⟩ := (isCompact_Icc : IsCompact (Icc a b)).tendsto_subseq
    (fun i => he (φ i))
  let j := φ ∘ τ
  have hj : StrictMono j := hφ.comp hτ
  have hh (i : ℕ) : |level (m i) (z i 0)| ≤ b := by
    rw [abs_of_pos (ha.trans_le (he i).1)]
    exact (he i).2
  have hdef := exact_defect (fun i => hB (j i)) (fun i => hd (j i))
    (fun i => hz (j i)) (by positivity : 0 < |R|+b*C+1) hb
    (fun i => initial_size (hB _) (hx (j i)) (hh _)) (fun i => hh (j i))
  obtain ⟨σ,Z,hσ,_,hZ,hQ,hsol⟩ := hdef.subsolution hb' hd'
    (hc'.restrict hτ) hτ' (fun i => level_shell (hB _) _)
  have hlevel : level u (Z 0) = E := (div_eq_iff (hb'.pos _).ne').mpr hQ
  obtain ⟨t₀,ht₀,hout⟩ := exits hn hb' hd' hsol
    ((ha.trans_le hE.1).trans_eq hlevel.symm) R
  apply hout.not_ge
  apply le_of_tendsto ((continuous_fst.tendsto (Z t₀)).comp (hZ.evaluate t₀)).norm
  obtain ⟨N,hN⟩ := exists_nat_gt t₀
  filter_upwards [eventually_ge_atTop N] with i hi
  let k := j (σ i)
  have hki : N ≤ k := (hi.trans (hσ.id_le i)).trans (hj.id_le _)
  have hkt : t₀ ≤ t k := hN.le.trans ((Nat.cast_le.mpr hki).trans
    (by linarith [ht k]))
  exact in_ball (hB k) (hd k) (hf k) (hz k) (ha.trans_le (he k).1)
    (hx k) (ht' k) t₀ ⟨ht₀,hkt⟩

#print axioms uniform_departure
end Helmholtz.HourD.Flight
end
