import NextA2Collect
import NextA2Subsequence
import NextD1Motion
import NextA1Energy
import HourBandTransfer

/-! Recover a uniform physical band from the measured row theorem.
An additional spectral plateau is chosen to contain the *whole*
measurement band. Its clock need not coincide with the Gram clock. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter Elliptic
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators BandGains media)
open Helmholtz.HourD.Flight (compactEscape regularized)
open Helmholtz.Paper.SmoothRows (smoothAt sourcePrior flatInterior scaledEmbedding)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open scoped Topology ContDiff

variable {S : Set Medium} {G U : Set Coeff} {l u L a b S₀ K k₀ d C Q R P h : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {D : Operators}

theorem band_plateau (ha : 0 < a) (hb : a ≤ b) :
    ∃ (χ : ℝ → ℝ) (s t : ℝ), TimeGap.Energy χ s t ∧ s^2 ≤ a^2 ∧ b^2 ≤ t^2 ∧
      ∀ E ∈ Icc (a^2) (b^2), χ E = 1 := by
  obtain ⟨χ,hr⟩ := range_cut (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hb 2)
  have hχ : Helmholtz.P1S4Profile.Profile χ :=
    ⟨hr.smooth,hr.compact,fun _ hx => hr.pos _ hx⟩
  obtain ⟨_,s,t,_,_,h,_,_⟩ := Early.energy_band hχ
  have h₁ := hr.one _ (left_mem_Icc.mpr (pow_le_pow_left₀ ha.le hb 2))
  have h₂ := hr.one _ (right_mem_Icc.mpr (pow_le_pow_left₀ ha.le hb 2))
  exact ⟨χ,s,t,h,(h.cover (subset_tsupport _ (h₁.trans_ne one_ne_zero))).1.le,
    (h.cover (subset_tsupport _ (h₂.trans_ne one_ne_zero))).2.le,hr.one⟩

def PriorAt (S : Set Medium) (μ : Measure Plane) (Q : ℝ) :=
  ∀ v ∈ S, ∀ h : ℝ, 0 < h → sourcePrior v.n (smoothAt μ v.n h) h Q

def HasRows (D : Operators) (μ : Measure Plane) (S : Set Medium) (a b : ℝ) :=
  ∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, c ≤ C → ∀ v : S,
    BandGains D v.val.n (smoothAt μ v.val.n h) a b h 2 C

theorem row_nonneg {m n : Coeff} (hh : 0 < h) (hab : a ≤ b)
    (hg : BandGains D m n a b h 2 C) : 0 ≤ C :=
  (norm_nonneg _).trans
    ((hg (a/h) ⟨le_rfl,div_le_div_of_nonneg_right hab hh.le⟩).original.2 0)

/-- The two constants here concern only the constant-coefficient
Laplacian and ordinary H² embedding on nested disks. -/
def FlatEstimates : Prop :=
  (∃ A : ℝ, 0 ≤ A ∧ flatInterior 3 A) ∧ (∃ P : ℝ, 0 ≤ P ∧ scaledEmbedding 3 P)

theorem uniform_rows (co : Cohort S G l u L) (geo : ∀ w ∈ G, Dynamics w)
    (fl : FlightData S G U μ d) (hu : media S ⊆ U)
    (ref : StaticConstruction.ReferenceRules) (speed : Terminal.FiniteSpeed)
    (phys : TimeGap.Physics Y U D S₀ k₀ K d) (hs : 5 ≤ S₀)
    (esc : compactEscape (regularized μ G)) (grad : PoissonGradient C) (hp : 0 ≤ C)
    (flat : FlatEstimates) (hq : 0 ≤ Q) (hprior : PriorAt S μ Q)
    (ha : 0 < a) (hb : a ≤ b) : HasRows D μ S a b := by
  obtain ⟨χ,s,t,hχ,h₁,h₂,h₃⟩ := band_plateau ha hb
  obtain ⟨T,«ω»,hω,hready,_⟩ := TimeGap.shared_clock ref phys.spectral speed esc phys.radius hχ hχ
  obtain ⟨⟨J,hJ,hi⟩,⟨P,hP,hj⟩⟩ := flat
  let goal (v : S) (h C : ℝ) := BandGains D v.val.n (smoothAt μ v.val.n h) a b h 2 C
  apply co.uniform_sample fl.unit goal
  intro σ w hw hlim
  obtain ⟨M⟩ := fl.motion σ
  obtain ⟨X⟩ := hready M.motion d (M.family.and (M.admitted.mono (fun _ h => h.1)))
  obtain ⟨f,c,_,_,hc,hv⟩ := potential (geo w hw).2 (by norm_num : (1:ℝ)<2)
    co.lower (co.floor w hw)
  have hf : Helmholtz.Concentration.Virial.flatOutside w 2 :=
    fun x hx => co.exterior w hw x (by linarith)
  obtain ⟨B,hg⟩ := TimeGap.physical_band ref phys (hχ.band hω) X M.motion fl.floor
    (M.admitted.mono (fun _ h => h.2)) hs grad hp (geo w hw).1 (co.first w hw).cd
    hlim (co.bounds hw) hf hc hv ha hq hJ hP hi hj h₁ h₂ h₃ u
  refine ⟨B,?_⟩
  filter_upwards [hg,self_mem_nhdsWithin] with h hh ht J' hJ'
  have hp' : 0 < h := ht
  have hn : (σ h).val.n ∈ media S := ⟨_,(σ h).property,rfl⟩
  have row := hh _ (hu hn) (co.first _ (co.contains hn)).bound
    (hprior _ (σ h).property h hp')
  exact promote_gains hp' (row_nonneg hp' hb row) hJ' row

theorem physical_of_rows (fl : FlightData S G U μ d) (hu : media S ⊆ U)
    (phys : TimeGap.Physics Y U D S₀ k₀ K d) (hs : 5 ≤ S₀)
    (ha : 0 < a) (hb : a ≤ b) (hr : HasRows D μ S a b) :
    PhysicalBand D μ S U S₀ K k₀ d a b := by
  obtain ⟨c,hc⟩ := hr
  obtain ⟨t,ht,hm⟩ := fl.member
  have hsml : ∀ᶠ h in 𝓝[>] (0:ℝ), k₀*h < a :=
    (show Continuous (fun h : ℝ => k₀*h) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show k₀*(0:ℝ)<a by simpa using ha))
  refine ⟨max 0 c,?_⟩
  filter_upwards [hc,hsml,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with h hg hk hh hl he C hC p hu₁ hu₂
  have hp : 0 < h := hh
  have hi : h ∈ Ioc (0:ℝ) t := ⟨hp,(show h < t from hl).le⟩
  have h₁ : p.1.n ∈ media S := ⟨_,hu₁,rfl⟩
  have h₂ : p.2.n ∈ media S := ⟨_,hu₂,rfl⟩
  obtain ⟨h₀,hc'⟩ := max_le_iff.mp hC
  exact paired_gains phys.lower (by linarith) phys.cuts phys.bounded fl.floor fl.unit
    ha hb hp (show h < 1 from he).le ((le_div_iff₀ hp).mpr hk.le)
    (hu h₁) (hu h₂) (hm _ h₁ h hi) (hm _ h₂ h hi) ⟨h₀,le_rfl⟩ ⟨h₀,le_rfl⟩
    (hg C hc' ⟨p.1,hu₁⟩) (hg C hc' ⟨p.2,hu₂⟩)

end Helmholtz.Nontrapping.ShellGain.Arc
end
