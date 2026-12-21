import FinishAFarBound
import NextD1Stability

/-! Independent Lemma 4.5 for every band and both physical fields.
Uniformity at all points is obtained by joining the compact-disk mass
and the exterior free test. The angular integral below uses dθ. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter Elliptic
open scoped Topology ContDiff Real
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators media PhysicalCuts CoreOptics ClassicalFacts
  BesselNormalization Escapes)
open Helmholtz.Radial.Circle (ν)
open Helmholtz.Paper.SmoothRows (smoothAt angleMass angular_mass totalSolution)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
set_option maxHeartbeats 1800000

variable {S : Set Medium} {G U : Set Coeff} {l u L a b S₀ K k₀ d Q W : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {D : Operators}

def TotalMass (D : Operators) (n : Coeff) (k B : ℝ) :=
  totalSolution n k (D.U n k) ∧
    ∀ x, (∫ θ, ‖D.U n k x θ‖^2 ∂ν) ≤ B

def FullDiskRows (D : Operators) (μ : Measure Plane) (S : Set Medium) :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ B : ℝ, 0 < B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ k : ℝ, a ≤ h*k → h*k ≤ b → ∀ n ∈ S,
      TotalMass D n.n k B ∧ TotalMass D (smoothAt μ n.n h) k B

/-- main.tex 432, 1042–1048 (C). Revert to the normalized measure dσ
on one full turn and retain the same choices for both media. -/
theorem FullDiskRows.normalized (H : FullDiskRows D μ S) (a b : ℝ)
    (ha : 0 < a) (hb : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ k : ℝ, a ≤ h*k → h*k ≤ b → ∀ n ∈ S, ∀ x : Plane,
        angleMass (D.U n.n k) x ≤ C ∧ angleMass (D.U (smoothAt μ n.n h) k) x ≤ C := by
  obtain ⟨B,hB,hs⟩ := H a b ha hb
  refine ⟨B/(2*π),by positivity,?_⟩
  filter_upwards [hs] with h hh k hk hk' n hn x
  obtain ⟨h₁,h₂⟩ := hh k hk hk' n hn
  exact ⟨div_le_div_of_nonneg_right (h₁.2 x) (by positivity),
    div_le_div_of_nonneg_right (h₂.2 x) (by positivity)⟩

#print axioms FullDiskRows.normalized

theorem total_mass {n : Coeff} {k M R : ℝ} (hc : PhysicalCuts D U S₀)
    (hn : n ∈ U) (hk : 0 < k) (hr : rowControl (diskRow 2 (D.r n k)) M)
    (he : ∀ x : Plane, 2 ≤ ‖x‖ → ‖D.r n k x‖ ≤ R) :
    TotalMass D n k ((max M R)^2+1) := by
  refine ⟨hc.total n hn k hk,?_⟩
  intro x
  have h : ‖D.r n k x‖ ≤ max M R := by
    rcases le_total ‖x‖ 2 with hx|hx
    · have ht := hr.2 x
      rw [disk_eval hx] at ht
      exact ht.trans (le_max_left _ _)
    exact (he x hx).trans (le_max_right _ _)
  have ht := angular_mass (hc.angular n hn k hk x)
  rw [angleMass] at ht
  have hv : (2:ℝ)*π ≠ 0 := by positivity
  rw [mul_right_cancel₀ hv ((div_eq_div_iff hv hv).mp ht)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (le_add_of_nonneg_right zero_le_one)

theorem Experiment.full_disk (E : Experiment S G U μ Y D l u L S₀ K k₀ d)
    (ht : TwoOrders Y) (hQ : 0 ≤ Q) (hp : PriorAt S μ Q) :
    FullDiskRows D μ S := by
  intro a b ha hb
  obtain ⟨P,hP,grad⟩ := E.poisson
  obtain ⟨M,hr⟩ := uniform_rows E.co E.geo E.flight E.include_raw E.reference E.finite
    E.physics E.size E.escape grad hP E.flat hQ hp ha hb
  obtain ⟨R,J,hR,hJ,he⟩ := Main.Far.exterior_bound E.physics.classical ht E.physics.lower
    (show 2 ≤ S₀ by linarith [E.size]) E.flight.floor E.physics.cuts E.physics.bounded
  obtain ⟨t,ht',hm⟩ := E.flight.member
  have hsml : ∀ᶠ h in 𝓝[>] (0:ℝ), J*h < a :=
    (show Continuous (fun h : ℝ => J*h) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show J*(0:ℝ)<a by simpa using ha))
  refine ⟨(max M R)^2+1,by positivity,?_⟩
  filter_upwards [hr,hsml,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht')]
    with h hrows hj hh hl k hk hu n hn
  have hpos : 0 < h := hh
  have hk' : k ∈ Icc (a/h) (b/h) := by
    rw [mem_Icc,div_le_iff₀ hpos,le_div_iff₀ hpos,mul_comm k]
    exact ⟨hk,hu⟩
  have hv := hrows M le_rfl ⟨n,hn⟩ k hk'
  have hj' := ((le_div_iff₀ hpos).mpr hj.le).trans hk'.1
  have hk₀ := hJ.trans_le hj'
  have hu₀ : n.n ∈ media S := ⟨n,hn,rfl⟩
  have hn₀ := E.include_raw hu₀
  have hn₁ := hm _ hu₀ h ⟨hpos,(show h < t from hl).le⟩
  exact ⟨total_mass E.physics.cuts hn₀ hk₀ hv.original (he k hj' _ hn₀),
    total_mass E.physics.cuts hn₁ hk₀ hv.smooth (he k hj' _ hn₁)⟩

theorem lemma_4_5 (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (ac : Analytical Y) (ht : TwoOrders Y) (ha : 0 < a)
    (hb : ∀ n ∈ S, ∀ x, a ≤ n.n x ∧ n.n x ≤ b)
    (he : Escapes S) (hW : 0 ≤ W)
    (hs : (∀ n ∈ S, C11 W n) ∨ (∀ n ∈ S, Sobolev (5/2) W n)) :
    ∃ D, FullDiskRows D stencilLaw S := by
  rcases hs with hs|hs
  · obtain ⟨_,D,_,_,_,E⟩ := experiment_c11 o.expand c hj ac seed_kernel ha hb he
      (by norm_num : (5:ℝ) ≤ 8) zero_lt_one hW hs
    obtain ⟨R,hR,hr⟩ := c11_coefficients ha hb hW hs
    exact ⟨D,E.full_disk ht hR.le (lipschitz_prior E.flight.unit hr)⟩
  obtain ⟨_,D,_,_,_,E⟩ := experiment_sobolev o.expand c hj ac seed_kernel ha hb he
    (by norm_num : (5:ℝ) ≤ 8) zero_lt_one hW hs
  exact ⟨D,E.full_disk ht ((zero_le_one.trans E.co.cap).trans (le_max_left _ _))
    (E.co.sobolev_prior E.flight.unit hW hs)⟩

#print axioms total_mass
#print axioms Experiment.full_disk
#print axioms lemma_4_5
end Helmholtz.Nontrapping.ShellGain.Arc
end
