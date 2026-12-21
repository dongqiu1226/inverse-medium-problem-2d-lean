import SpectralTail21
import ChartRules21
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp} {p : Transfer ν M a D f}
    {S : SphereChart (Waves ν)} {Q B : Family (Waves ν)}
set_option maxHeartbeats 2000000

def EnergyMask (b B : ℝ) (χ : ℝ → ℝ) :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioi (0:ℝ) ∧
  (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧ ∀ z ∈ Icc b B, χ z = 1

theorem exists_mask {b B : ℝ} (hb : 0 < b) (hB : b < B) :
    ∃ χ : ℝ → ℝ, EnergyMask b B χ := by
  let χ : ContDiffBump ((B+b)/2) := ⟨(B-b)/2,B/2,by linarith,by linarith⟩
  refine ⟨χ,χ.contDiff,χ.hasCompactSupport,?_,fun z => ⟨χ.nonneg,χ.le_one⟩,?_⟩
  · intro z hz
    rw [χ.tsupport_eq,Metric.mem_closedBall,Real.dist_eq] at hz
    have h : |z-(B+b)/2| ≤ B/2 := hz
    exact show 0 < z from by linarith [(abs_le.mp h).1]
  intro z hz
  apply χ.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq]
  change |z-(B+b)/2| ≤ (B-b)/2
  exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem energy_neighborhood (hq : (calculus A p S k).admissible Q)
    {x : PhasePt} (hx : x ∈ (calculus A p S k).support Q)
    {b B : ℝ} (h : chartEnergy f x ∈ Ioo b B) :
    ∀ᶠ y in 𝓝 x, chartEnergy f y ∈ Ioo b B := by
  have hx' := (confined A p S k Q hq hx).1
  have hd : ∀ᶠ y : PhasePt in 𝓝 x, y.1 ∈ D :=
    continuous_fst.continuousAt.eventually (p.round.region.mem_nhds hx')
  rw [chart_energy p.bg p.round hx'] at h
  have hc : Continuous (fun y => radialNorm M y / a) := (radial_cont p.bg).div_const a
  filter_upwards [hd,hc.continuousAt.eventually (isOpen_Ioo.mem_nhds h)] with y hy he
  rw [chart_energy p.bg p.round hy]
  exact he

def localized (χ : ℝ → ℝ) (g : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) :=
  χ z.2.2 * g z

theorem localized_smooth {b B : ℝ} {χ : ℝ → ℝ} (hm : EnergyMask b B χ)
    {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      ∀ z : ℝ, 0 < z → ContDiffAt ℝ ∞ g (u,v,z)) :
    ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      ∀ z : ℝ, ContDiffAt ℝ ∞ (localized χ g) (u,v,z) := by
  intro u hu v hv z
  by_cases hz : 0 < z
  · have hc : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => χ x.2.2) :=
      hm.1.comp (contDiff_snd.comp contDiff_snd)
    exact hc.contDiffAt.mul (hg u hu v hv z hz)
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  have he : z ∉ tsupport χ := fun h => hz (hm.2.2.1 h)
  have ho : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
  have ht : Continuous (fun x : ℝ × ℝ × ℝ => x.2.2) := continuous_snd.comp continuous_snd
  filter_upwards [ht.continuousAt.eventually (ho.mem_nhds (show (u,v,z).2.2 ∈ (tsupport χ)ᶜ from he))]
    with y hy
  exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _

#print axioms localized_smooth
#print axioms energy_neighborhood
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
