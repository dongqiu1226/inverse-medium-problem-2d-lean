import HourPairedWindows
import HourDClassEscape
import NextA2Plan

/-! §4. A different medium at every scale is allowed. The limiting
coefficient is identified on the entire plane, including the free region. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.HourD Helmholtz.HourD.Flight
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Interfaces (Trajectory Hamilton Smoothing LimitUniqueness)
open Helmholtz.Paper.SmoothRows (smoothAt rho)
open Helmholtz.Paper.SmoothFamily (signed_converges mollify_zero)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.WaveWindow.Control (Eligible LimitCompact)

theorem hamiltonian {m : Coeff} {z : ℝ → Plane × Plane} (h : actual m z) :
    Trajectory m (z 0) z := by
  refine ⟨rfl,?_⟩
  intro t
  obtain ⟨hx,v,hp,hv⟩ := h t
  have he : v = (‖(z t).2‖^2 / (m (z t).1)^2) • gradient m (z t).1 := by
    let w := v - (‖(z t).2‖^2 / (m (z t).1)^2) • gradient m (z t).1
    have hw : inner ℝ w w = 0 := by
      conv => lhs; arg 2; unfold w
      rw [inner_sub_right,hv,real_inner_smul_right,real_inner_comm (gradient m (z t).1) w,
        inner_gradient_left,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hw)
  rw [he] at hp
  exact hx.prodMk hp

theorem trajectory_unique {m : Coeff} (hf : CompleteFlow m) (z : Plane × Plane) :
    ∃! u, Trajectory m z u := by
  obtain ⟨u,hu,ha⟩ := hf.1 z.1 z.2
  refine ⟨u,⟨hu,(hamiltonian ha).2⟩,?_⟩
  intro v hv
  exact actual.eq_of_initial hf.2.1 (actual_of_trajectory hv) ha (hv.1.trans hu.symm)

variable {S : Set Medium} {G G' : Set Coeff} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {d : ℝ}

def pathAt (μ : Measure Plane) (σ : ℝ → S) (h : ℝ) := smoothAt μ (σ h).val.n h

structure FlightData (S : Set Medium) (G G' : Set Coeff) (μ : Measure Plane) (d : ℝ) : Prop where
  unit : ∀ᵐ y ∂μ, ‖y‖ ≤ 1
  contains : media S ⊆ G
  compact : LimitCompact G G
  first : ∃ D, ∀ n ∈ G, FirstBound n D ∧ flatOutside n 1
  complete : ∀ n ∈ G, CompleteFlow n
  peano : LinearPeano
  smooth : ∀ σ : ℝ → S, Smoothing (pathAt μ σ)
  member : ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ media S, ∀ h ∈ Ioc (0:ℝ) δ, smoothAt μ m h ∈ G'
  floor : ∀ m ∈ G', Eligible d m

theorem FlightData.unique (s : FlightData S G G' μ d) (σ : ℝ → S) :
    LimitUniqueness (pathAt μ σ) := by
  intro r n hr _ _ hconv z _
  let f := fun i : ℕ => (σ (r i)).val.n
  have hf : ∀ i, f i ∈ G := fun i => s.contains ⟨_,(σ (r i)).property,rfl⟩
  obtain ⟨φ,hφ,m,hm,hf'⟩ := s.compact f hf
  obtain ⟨D,hd⟩ := s.first
  have hr' := hr.comp hφ.tendsto_atTop
  have ht := small_radius hr'
  have hu := signed_converges (f:=f ∘ φ) (fun i => hd _ (hf _)) (hd m hm) hf' μ ht
  rw [mollify_zero] at hu
  have he : n = m := by
    funext x
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    by_contra! h
    have he : 0 < |n x-m x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
    let ε := |n x-m x|/3
    have hε : 0 < ε := div_pos he (by norm_num)
    obtain ⟨i,hi,hj,hp,hq⟩ := ((hφ.tendsto_atTop.eventually
      (hconv {x} (isCompact_singleton) ε hε)).and ((hu ε hε).and
      ((tendsto_nhdsWithin_iff.mp hr').2.and
      (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))))).exists
    have h₁ : |pathAt μ σ (r (φ i)) x-n x| < ε :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans_lt (hi x (mem_singleton x))
    have h₂ : |pathAt μ σ (r (φ i)) x-m x| ≤ ε := by
      rcases le_or_gt ‖x‖ 3 with h₃|h₃
      · exact (hj x h₃).1
      have hrp : 0 < r (φ i) := hp
      have hrq : r (φ i)^rho < 1/2 := hq
      have hflat : flatOutside (pathAt μ σ (r (φ i))) (3/2) :=
        fun y hy => mollify_exterior s.unit (Real.rpow_nonneg hrp.le _)
          (hd _ (hf (φ i))).2 (by linarith)
      rw [hflat x (by linarith),(hd m hm).2 x (by linarith),sub_self,abs_zero]
      exact hε.le
    have htri := abs_sub_le (n x) (pathAt μ σ (r (φ i)) x) (m x)
    rw [abs_sub_comm] at h₁
    unfold ε at h₁ h₂
    linarith
  subst n
  exact trajectory_unique (s.complete m hm) z

end Helmholtz.Nontrapping.ShellGain.Arc
end
