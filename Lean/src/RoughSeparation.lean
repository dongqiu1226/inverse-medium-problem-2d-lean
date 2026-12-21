import MovingOrbit
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (Trajectory Pair Kernel Op Cutoff separatedAt Represents)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Resolvent (operator)
open Helmholtz.Main.Evaluation
namespace Helmholtz.Nontrapping.ShellGain.Arc
set_option maxHeartbeats 2400000
variable {A : Set Medium} {G U : Set Coeff} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {δ l u ε T : ℝ} {b d : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ}

theorem FlightData.uniform_approximation (s : FlightData A G U μ δ) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : A, ∀ x,
      |smoothAt μ v.val.n h x - v.val.n x| ≤ ε ∧
      ‖fderiv ℝ (smoothAt μ v.val.n h) x - fderiv ℝ v.val.n x‖ ≤ ε := by
  by_contra hn
  obtain ⟨r,hr,hbad⟩ := exists_seq_forall_of_frequently (Filter.not_eventually.mp hn)
  have ex : ∀ i, ∃ v : A, ¬ ∀ x,
      |smoothAt μ v.val.n (r i) x - v.val.n x| ≤ ε ∧
      ‖fderiv ℝ (smoothAt μ v.val.n (r i)) x - fderiv ℝ v.val.n x‖ ≤ ε :=
    fun i => not_forall.mp (hbad i)
  choose v hv using ex
  obtain ⟨φ,m,_,_,raw,reg⟩ := s.paired_limits v hr
  obtain ⟨i,hi,hj⟩ := ((raw _ (half_pos he)).and (reg _ (half_pos he))).exists
  apply hv (φ i)
  intro x
  constructor
  · refine (abs_sub_le _ (m x) _).trans ?_
    rw [abs_sub_comm (m x)]
    exact (add_le_add (hj x).1 (hi x).1).trans (add_halves ε).le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ m x) _).trans ?_
  rw [norm_sub_rev (fderiv ℝ m x)]
  exact (add_le_add (hj x).2 (hi x).2).trans (add_halves ε).le

private theorem energy_change {p a c E M : ℝ} (ha : l ≤ a) (hl : 0 < l)
    (hc : 0 < c) (hm : 0 < M) (hd : |c-a| ≤ ε/2*l/M)
    (hp : 0 ≤ p) (hu : p/c ≤ M) (hE : |p/c-E| < ε/2) : |p/a-E| < ε := by
  have h := hl.trans_le ha
  have eq : p/a-p/c = p/c * (c-a) / a := by field_simp
  have hy : |p/a-p/c| ≤ ε/2 := by
    rw [eq, abs_div, abs_mul, abs_of_pos h, abs_of_nonneg (div_nonneg hp hc.le)]
    apply (div_le_iff₀ h).mpr
    calc
      _ ≤ M * |c-a| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
      _ ≤ ε/2*l := by rw [mul_comm]; exact (le_div_iff₀ hm).mp hd
      _ ≤ ε/2*a := mul_le_mul_of_nonneg_left ha ((abs_nonneg _).trans hE.le)
  exact (abs_sub_le _ (p/c) _).trans_lt ((add_lt_add_of_le_of_lt hy hE).trans_eq (add_halves ε))

/-- The separation test may be made on the original Hamiltonian.
The energy window bounds momentum even for a pure position cutoff. -/
theorem FlightData.transfer_separation (s : FlightData A G U μ δ)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u)
    (hd : Cutoff d D) (H : Profile χ) (ht : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : A, ∀ t : ℝ, |t| ≤ T →
      separatedAt (fun _ => v.val.n) (fun _ => orbit v.val.n) b d χ ε h t →
      separatedAt (smoothAt μ v.val.n) (fun k => orbit (smoothAt μ v.val.n k)) b d χ (ε/2) h t := by
  obtain ⟨K,hK,hk⟩ := hd.1
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨L,hL⟩ := H.compact.isCompact.isBounded.exists_norm_le
  let M := |L| + ε
  have hm : 0 < M := by unfold M; positivity
  let Z := Metric.closedBall (0:Plane) (R+ε) ×ˢ
    Metric.closedBall (0:Plane) (Real.sqrt (M*(u+l)))
  have hz : IsCompact Z := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  filter_upwards [hk,s.uniform_approximation (half_pos hl),
    s.uniform_approximation (show 0 < ε/2*l/M by positivity),
    s.shadow hz ht (half_pos he)] with h hk' ha hc hs v t hT sep z w dz dw en
  obtain ⟨E,hE,hp⟩ := en
  have hv := hu _ v.property z.1
  have hh := abs_le.mp (ha v z.1).1
  have hpos : 0 < smoothAt μ v.val.n h z.1 := by linarith
  have hub : ‖z.2‖^2 / smoothAt μ v.val.n h z.1 ≤ M := by
    have h₀ := hL E hE
    rw [Real.norm_eq_abs] at h₀
    unfold M
    linarith [(abs_lt.mp hp).2, le_abs_self E, le_abs_self L]
  have hmem : z ∈ Z := by
    constructor
    · obtain ⟨y,hy,hzy⟩ := dz
      rw [Metric.mem_closedBall,dist_zero_right]
      have h₁ : dist z.1 y.1 ≤ dist z y := by rw [Prod.dist_eq]; exact le_max_left _ _
      have h₂ := dist_triangle z.1 y.1 0
      rw [dist_zero_right,dist_zero_right] at h₂
      linarith only [h₁,h₂,hzy,he,hR y.1 (hk'.2 y hy)]
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (((div_le_iff₀ hpos).mp hub).trans
      (mul_le_mul_of_nonneg_left (by linarith) hm.le))
  have changeE := energy_change hv.1 hl hpos hm (hc v z.1).1 (sq_nonneg _) hub hp
  have hsep := sep z w (by obtain ⟨y,hy,i⟩ := dz; exact ⟨y,hy,by linarith⟩)
    (by obtain ⟨y,hy,i⟩ := dw; exact ⟨y,hy,by linarith⟩) ⟨E,hE,changeE⟩
  have hnear := hs v z hmem t hT
  rw [← dist_eq_norm,dist_comm] at hnear
  change ε ≤ dist (orbit v.val.n t z) w at hsep
  change ε/2 ≤ dist (orbit (smoothAt μ v.val.n h) t z) w
  linarith [dist_triangle (orbit v.val.n t z) (orbit (smoothAt μ v.val.n h) t z) w]

#print axioms FlightData.transfer_separation
end Helmholtz.Nontrapping.ShellGain.Arc
end
