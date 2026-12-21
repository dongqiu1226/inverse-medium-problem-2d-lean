import WFC2ScatterJet
import WFC2Joint

/-! TeX 2286–2296, 2586–2604, C. Produce every analytic hypothesis
of window_from_variations except the odd-order decay. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace GeneratorScales
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))
    (M : Model ℂ) (F : ℝ → DiskOp) {B : ℂ → ℂ}

theorem jet_power {A N k : ℝ} (hA : 0 ≤ A) (hN : 1 ≤ N) (hk : 1 ≤ k)
    {m i J : ℕ} (hi : i ≤ m) (hk' : k ≤ N^J) :
    (1+A*k^3)*k^i ≤ (1+A)*N^((J*(3+m):ℕ):ℝ) := by
  rw [Real.rpow_natCast, pow_mul]
  have hk₀ := zero_le_one.trans hk
  calc
    _ ≤ ((1+A)*k^3)*k^m := by
      apply mul_le_mul _ (pow_le_pow_right₀ hk hi) (pow_nonneg hk₀ _) (by positivity)
      rw [add_mul,one_mul]
      exact add_le_add (one_le_pow₀ hk) le_rfl
    _ = (1+A)*k^(3+m) := by rw [pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk₀ hk' _) (by positivity)

include basis in
set_option maxHeartbeats 2200000 in
theorem analytic_jets (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (m J : ℕ) :
    ∃ P s : ℝ, 0 < P ∧ 0 ≤ s ∧ ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J),
      (∀ i ≤ m, ‖iteratedDeriv i (commonScatter M F N k) 0‖ ≤ P*N^s) ∧
      JointJets basis M F N k := by
  obtain ⟨N₀,hn₀,hjoints⟩ := joint_slab basis M F bg hb hj hu hf
  obtain ⟨D,hD,hprofile⟩ := M.profile_margin bg hb
  let R := Real.sqrt (area.real univ * (2*π))
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨C,hC,hmedium⟩ := medium_bound area coordinates M bg
    (show (1:ℝ) ≤ 93+R by linarith)
  have hc : 1 ≤ C := by linarith
  have hc' := zero_lt_one.trans_le hc
  have hA : 0 ≤ scatterCost m C := by
    unfold scatterCost fieldCost
    positivity
  refine ⟨1+scatterCost m C,((J*(3+m):ℕ):ℝ),by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop N₀] with N hn hn'
  intro k hkg
  have hN := hD.trans hn
  have hN' := zero_lt_one.trans_le hN
  have hk := (one_le_pow₀ hN).trans hkg.1
  have hk' := zero_lt_one.trans_le hk
  have hz : |(0:ℝ)| ≤ (N^3)⁻¹ := by rw [abs_zero]; positivity
  let x : Regime := ⟨N,0,k⁻¹,hN,hz,inv_pos.mpr hk'⟩
  have hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u) :=
    fun u h => hprofile N hn u (le_of_lt h)
  have hR : ‖mediumGreen M N (F k) 0‖ ≤ C*k := by
    have hh := (physical_volume M N 0 (hf k hk).2 (inv_pos.mpr hk')
      (inv_le_one_of_one_le₀ hk) (hv 0 (opened_mem N 0 hN hz))).2.2
    rw [inv_inv] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hk'.le)
  obtain ⟨U,hU,he⟩ := incident_columns area coordinates k basis
  have huc : ‖U‖ ≤ C := by
    have h : ‖U‖ = R := by unfold R;rw [← he,Real.sqrt_sq (norm_nonneg _)]
    linarith
  have hjet := scatter_jet basis M N k (F k) hc hN hk (hf k hk).2 hv
    (hmedium x).1 ((hmedium x).2 0 hz) hR U hU huc m
  exact ⟨fun i hi => (hjet.size i hi).trans (jet_power hA hN hk hi hkg.2),
    (hjoints N hn' k hk).1⟩

#print axioms jet_power
#print axioms analytic_jets
end Cone
end Helmholtz.Instability.P1HS