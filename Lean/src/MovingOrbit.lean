import FamilyKernels

/-! Uniform shadowing for the signed smoothing in Lemma 4.2.
The rough and smoothed rays start at the same moving phase point.
Only the limiting coefficient needs uniqueness for the compactness argument. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical
open Helmholtz.Data (Medium Plane)
open Helmholtz.HourD.Flight
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Interfaces (Trajectory Pair)
open Helmholtz.Paper.SmoothRows (smoothAt rho)
open Helmholtz.Paper.SmoothFamily (signed_converges mollify_zero signed_smooth)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (mollify_exterior)
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Main.Evaluation (orbit)
namespace Helmholtz.Nontrapping.ShellGain.Arc
set_option maxHeartbeats 1800000
variable {A : Set Medium} {G U : Set Coeff} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {δ : ℝ}

theorem orbit_trajectory {m : Coeff} {z : Pair} (h : ∃ u, Trajectory m z u) :
    Trajectory m z (fun t => orbit m t z) := by
  simpa only [orbit,dif_pos h] using (show Trajectory m z h.choose from h.choose_spec)

theorem FlightData.orbits (s : FlightData A G U μ δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : A, ∀ z : Pair,
      Trajectory (smoothAt μ v.val.n h) z (fun t => orbit (smoothAt μ v.val.n h) t z) := by
  let P := fun (v : A) (h : ℝ) => ∀ z : Pair,
    Trajectory (smoothAt μ v.val.n h) z (fun t => orbit (smoothAt μ v.val.n h) t z)
  have path (σ : ℝ → A) : ∀ᶠ h in 𝓝[>] (0:ℝ), P (σ h) h := by
    obtain ⟨M⟩ := s.motion σ
    filter_upwards [M.motion.solves] with h hh z
    exact orbit_trajectory ⟨_,hh z⟩
  obtain ⟨_,_,hp⟩ := Late.common_cost (Q:=fun i h _ _ => P i h)
    (fun σ => ⟨0,fun _ => (path σ).mono fun _ h _ _ => h⟩)
  exact hp 0

theorem converging_orbits {m : Coeff} (hm : CompleteFlow m)
    {a : ℕ → Coeff} (hc : convergesC1 a m) (hd : ∀ i, ContDiff ℝ 1 (a i))
    {x : ℕ → Pair} {z : Pair} (hx : Tendsto x atTop (𝓝 z))
    (hs : ∀ i, Trajectory (a i) (x i) (fun t => orbit (a i) t (x i))) :
    UniformTime (fun i t => orbit (a i) t (x i)) (fun t => orbit m t z) := by
  have hz := orbit_trajectory (trajectory_unique hm z).exists
  refine hm.2.2 _ (actual_of_trajectory hz) a hc hd _ (fun i => actual_of_trajectory (hs i)) ?_
  simp only [fun i => (hs i).1,hz.1]
  exact hx

/-- One subsequence works simultaneously for the unregularized and the
signed two-dilate coefficients. In particular the second limit cannot
depend on the smoothing scale, even when that scale repeats. -/
theorem FlightData.paired_limits (s : FlightData A G U μ δ)
    (v : ℕ → A) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∃ (φ : ℕ → ℕ) (m : Coeff), StrictMono φ ∧ m ∈ G ∧
      convergesC1 (fun i => (v (φ i)).val.n) m ∧
      convergesC1 (fun i => smoothAt μ (v (φ i)).val.n (r (φ i))) m := by
  let f := fun i => (v i).val.n
  have hf (i : ℕ) : f i ∈ G := s.contains ⟨_,(v i).property,rfl⟩
  obtain ⟨φ,hφ,m,hm,hf'⟩ := s.compact f hf
  obtain ⟨D,hd⟩ := s.first
  have hr' := hr.comp hφ.tendsto_atTop
  have ht := small_radius hr'
  have hu := signed_converges (f:=f ∘ φ) (fun i => hd _ (hf _)) (hd m hm) hf' μ ht
  rw [mollify_zero] at hu
  refine ⟨φ,m,hφ,hm,?_,?_⟩
  · intro ε hε
    filter_upwards [hf' ε hε] with i hi x
    rcases le_or_gt ‖x‖ 3 with hx|hx
    · exact hi x hx
    have hx' : 1 < ‖x‖ := by linarith
    change |f (φ i) x - m x| ≤ ε ∧ ‖fderiv ℝ (f (φ i)) x - fderiv ℝ m x‖ ≤ ε
    simp [(hd _ (hf (φ i))).2 x hx',(hd _ (hf (φ i))).2.deriv hx',(hd _ hm).2 x hx',
      (hd _ hm).2.deriv hx',hε.le]
  intro ε hε
  filter_upwards [hu ε hε,(tendsto_nhdsWithin_iff.mp hr').2,
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi hp hq x
  rcases le_or_gt ‖x‖ 3 with hx|hx
  · exact hi x hx
  have hh : 0 < r (φ i) := hp
  have hr₀ : r (φ i)^rho < 1/2 := hq
  have hflat : flatOutside (smoothAt μ (v (φ i)).val.n (r (φ i))) (3/2) :=
    fun y hy => mollify_exterior s.unit (Real.rpow_nonneg hh.le _) (hd _ (hf (φ i))).2 (by linarith)
  have h₁ : 3/2 < ‖x‖ := by linarith
  have h₂ : 1 < ‖x‖ := by linarith
  simp [hflat x h₁,hflat.deriv h₁,(hd _ hm).2 x h₂,(hd _ hm).2.deriv h₂,hε.le]

theorem FlightData.shadow (s : FlightData A G U μ δ) {Z : Set Pair} (hk : IsCompact Z)
    {T ε : ℝ} (ht : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : A, ∀ z ∈ Z, ∀ t : ℝ, |t| ≤ T →
      ‖orbit (smoothAt μ v.val.n h) t z - orbit v.val.n t z‖ ≤ ε := by
  by_contra hn
  have bad := (Filter.not_eventually.mp hn).and_eventually s.orbits
  obtain ⟨r,hr,hbad⟩ := exists_seq_forall_of_frequently bad
  have ex := fun i => (hbad i).1
  push Not at ex
  choose v x hx t hT hfail using ex
  obtain ⟨z,_,ψ,hψ,hx'⟩ := hk.tendsto_subseq hx
  obtain ⟨φ,m,hφ,hm,raw,reg⟩ := s.paired_limits (v ∘ ψ) (hr.comp hψ.tendsto_atTop)
  let j := ψ ∘ φ
  have hx₀ : Tendsto (x ∘ j) atTop (𝓝 z) := hx'.comp hφ.tendsto_atTop
  have hv (i : ℕ) : (v (j i)).val.n ∈ G := s.contains ⟨_,(v (j i)).property,rfl⟩
  obtain ⟨_,hd⟩ := s.first
  have a := converging_orbits (s.complete _ hm) raw (fun i => (hd _ (hv i)).1.cd)
    hx₀ (fun i => orbit_trajectory (trajectory_unique (s.complete _ (hv i)) _).exists)
  have b := converging_orbits (s.complete _ hm) reg
    (fun i => signed_smooth (hd _ (hv i)).1 μ _) hx₀ (fun i => (hbad (j i)).2 _ _)
  obtain ⟨i,hi,hi'⟩ := ((a T ht _ (half_pos he)).and (b T ht _ (half_pos he))).exists
  apply (hfail (j i)).not_ge
  exact (norm_sub_le_norm_sub_add_norm_sub _ (orbit m (t (j i)) z) _).trans
    ((add_le_add (hi' _ (hT (j i))) (by rw [norm_sub_rev]; exact hi _ (hT (j i)))).trans
      (add_halves ε).le)

#print axioms FlightData.shadow
end Helmholtz.Nontrapping.ShellGain.Arc
end
