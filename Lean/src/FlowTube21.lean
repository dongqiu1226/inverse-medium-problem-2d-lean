import EnergyCut21
/-! Produce a single compact trace set for all times and every
initial point of the essential support. -/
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

theorem phase_open (p : Transfer ν M a D f) : IsOpen (phaseOpen M D) :=
  (p.round.region.preimage continuous_fst).inter (isOpen_lt continuous_const (radial_cont p.bg))

theorem energy_smooth (p : Transfer ν M a D f) :
    ∀ x ∈ phaseOpen M D, ContDiffAt ℝ ∞ (chartEnergy f) x := by
  intro x hx
  have hp := index_pos p.bg x.1
  have hn : x.2 ≠ 0 := by
    intro he
    have h := hx.2
    norm_num [radialNorm,he] at h
  have hr : ContDiffAt ℝ ∞ (fun y : PhasePt => 1+M.r y.1) x :=
    contDiffAt_const.add (M.sr.comp contDiff_fst).contDiffAt
  have hs := hr.sqrt hp.ne'
  have h2 : ContDiffAt ℝ ∞ (fun y : PhasePt => y.2) x := contDiff_snd.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun y => radialNorm M y / a) x :=
    ((h2.norm ℝ hn).div hs (Real.sqrt_pos.mpr hp).ne').div_const a
  apply hd.congr_of_eventuallyEq
  filter_upwards [(phase_open p).mem_nhds hx] with y hy
  exact chart_energy p.bg p.round hy.1

def Backwards (g : PhasePt → ℝ) (T : ℝ) (U : Set PhasePt) (x : PhasePt)
    (Y : ℝ → PhasePt) :=
  Y 0 = x ∧ ContinuousOn Y (Icc 0 T) ∧ MapsTo Y (Icc 0 T) U ∧
    (∀ s ∈ Icc 0 T, 0 < g (Y s)) ∧
    ∀ s ∈ Ioo 0 T, ∃ u w : ℂ, HasDerivAt (fun r => (Y r).1) u s ∧
      HasDerivAt (fun r => (Y r).2) w s ∧
      ∀ v : ℂ, HasDerivAt (fun t : ℝ => g ((Y s).1,(Y s).2+t • v)) (-inner ℝ v u) 0 ∧
        HasDerivAt (fun t : ℝ => g ((Y s).1+t • v,(Y s).2)) (inner ℝ v w) 0

/-- Continuous dependence of solutions of smooth autonomous ODEs
on their initial data. No operators or chart data occur here. -/
def SmoothDependence :=
  ∀ (g : PhasePt → ℝ) (U : Set PhasePt), IsOpen U →
  (∀ x ∈ U, ContDiffAt ℝ ∞ g x) →
  ∀ T : ℝ, 0 < T → ∀ K : Set PhasePt, IsCompact K →
  ∀ Y : PhasePt → ℝ → PhasePt, (∀ x ∈ K, Backwards g T U x (Y x)) →
    ContinuousOn (fun z : PhasePt × ℝ => Y z.1 z.2) (K ×ˢ Icc 0 T)

theorem compact_trace (dep : SmoothDependence)
    (hq : (calculus A p S k).admissible Q) {V : Set PhasePt}
    {T : ℝ} (ht : 0 < T) (hv : V ⊆ phaseOpen M D)
    (arcs : ∀ x ∈ (calculus A p S k).support Q, HamiltonArc (chartEnergy f) T x V) :
    ∃ (Y : PhasePt → ℝ → PhasePt) (W : Set PhasePt), IsCompact W ∧ W ⊆ V ∧
    ∀ x ∈ (calculus A p S k).support Q, Backwards (chartEnergy f) T W x (Y x) := by
  classical
  let K := (calculus A p S k).support Q
  have h (x : PhasePt) : ∃ Y : ℝ → PhasePt, x ∈ K → Backwards (chartEnergy f) T V x Y := by
    by_cases hx : x ∈ K
    · obtain ⟨Y,hY⟩ := arcs x hx
      exact ⟨Y,fun _ => hY⟩
    exact ⟨fun _ => x,fun h' => (hx h').elim⟩
  choose Y hY using h
  have sol (x) (hx : x ∈ K) : Backwards (chartEnergy f) T (phaseOpen M D) x (Y x) := by
    obtain ⟨e,c,m,r⟩ := hY x hx
    exact ⟨e,c,fun s hs => hv (m hs),r⟩
  have hc := dep _ _ (phase_open p) (energy_smooth p) T ht K (live_compact hq) Y sol
  refine ⟨Y,_,((live_compact hq).prod isCompact_Icc).image_of_continuousOn hc,?_,?_⟩
  · rintro _ ⟨⟨x,t⟩,⟨hx,ht'⟩,rfl⟩
    exact (hY x hx).2.2.1 ht'
  intro x hx
  obtain ⟨e,c,_,r⟩ := hY x hx
  exact ⟨e,c,fun t ht' => ⟨(x,t),⟨hx,ht'⟩,rfl⟩,r⟩

#print axioms compact_trace
#print axioms energy_smooth
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
