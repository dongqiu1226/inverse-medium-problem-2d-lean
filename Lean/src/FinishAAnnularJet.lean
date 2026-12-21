import HourBHankel
import HourBCutoffs

/-! §4.5, exterior observations. Differentiate only the free Green
function. The two fixed orders and the distance 1/4 from the pole
supply constants uniform over the whole exterior. -/
noncomputable section
namespace Helmholtz.Main.Far
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Radial (Profile Relations nextD)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.Upper.Defect
set_option maxHeartbeats 1400000

variable {H : Profile} {y x : Plane} {k r : ℝ}

theorem orders (d : Relations H) (j : ℕ) :
    ContDiffOn ℝ j (H 0) (Ioi 0) ∧ ContDiffOn ℝ j (H 1) (Ioi 0) := by
  have h₀ : DifferentiableOn ℝ (H 0) (Ioi 0) :=
    fun t ht => (d.1 t ht).differentiableAt.differentiableWithinAt
  have h₁ : DifferentiableOn ℝ (H 1) (Ioi 0) :=
    fun t ht => (d.2 0 t ht).differentiableAt.differentiableWithinAt
  induction j with
  | zero =>
    simpa only [Nat.cast_zero,contDiffOn_zero] using
      And.intro h₀.continuousOn h₁.continuousOn
  | succ j ih =>
    have h : ContDiffOn ℝ j (nextD H 0) (Ioi 0) :=
      ih.1.sub (((contDiffOn_const (c:=(((0+1 : ℕ) : ℝ)))).div contDiffOn_id
        (fun t ht => (show (0 : ℝ) < t from ht).ne')).smul ih.2)
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨⟨h₀,by simp,ih.2.neg.congr fun t ht => (d.1 _ ht).deriv⟩,
      ⟨h₁,by simp,h.congr fun t ht => (d.2 0 _ ht).deriv⟩⟩

theorem source_regular (d : Relations H) (hk : 0 < k) (hx : x ≠ y) (j : ℕ) :
    ContDiffAt ℝ j (freesource H y k) x := by
  have ht : k*‖x-y‖ ∈ Ioi (0:ℝ) := mul_pos hk (norm_sub_pos_iff.mpr hx)
  have hr : ContDiffAt ℝ j (radialDist y) x :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x (contDiffAt_id.sub contDiffAt_const)
  exact contDiffAt_const.mul (((orders d j).1.contDiffAt
    (isOpen_Ioi.mem_nhds ht)).comp x (contDiffAt_const.mul hr))

theorem fixed_amplitude (ht : TwoOrders H) :
    ∃ M K : ℝ, 0 < M ∧ 1 ≤ K ∧ ∀ k : ℝ, K ≤ k → ∀ r : ℝ, 1/4 ≤ r →
      ∀ j : ℕ, j ≤ 1 → ‖hankelScale k * H j (k*r)‖ ≤ M := by
  obtain ⟨C,T,hC,hT,h⟩ := ht.2
  have ha : (0:ℝ) < 1/4 := by norm_num
  have hp := flatPrincipal_pos ha
  refine ⟨C*(flatPrincipal (1/4)/(1/4)^2) + 2*flatPrincipal (1/4),
    max 4 (4*T),by positivity,by exact le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro k hk r hr j hj
  obtain ⟨hk₀,hk'⟩ := max_le_iff.mp hk
  have hk₁ : 0 < k := by linarith
  have hr₀ := ha.trans_le hr
  have hkr : 1 ≤ k*r := by nlinarith
  have ht' : T ≤ k*r := by nlinarith
  have hM : flatPrincipal r ≤ flatPrincipal (1/4) := by
    rw [flat_principal_eq hr₀,flat_principal_eq ha,← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr (by positivity)))
  have ht₂ : ‖hankelScale k * hankelFirst j (k*r)‖ ≤ 2*flatPrincipal (1/4) := by
    have hz : |4*(j:ℝ)^2-1| ≤ 8*(k*r) := by
      rw [abs_le]
      constructor <;> interval_cases j <;> norm_num <;> nlinarith
    have hw : ‖(1:ℂ)+Complex.I*(((4*(j:ℝ)^2-1)/(8*(k*r)):ℝ):ℂ)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_div,abs_of_pos (show 0 < 8*(k*r) by positivity)]
      have := (div_le_one (show 0 < 8*(k*r) by positivity)).mpr hz
      linarith
    rw [hankelFirst,norm_mul,hankel_scale_norm,norm_mul,norm_mul,
      Simple.PhaseLift.wave_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ hankelRoot (k*r) from Real.sqrt_nonneg _),
      ← mul_assoc,scale_root hk₁ hr₀,mul_comm (2:ℝ)]
    exact mul_le_mul hM hw (norm_nonneg _) hp.le
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ ht₂)
  apply (scaled_hankel hk₁ hr₀ (h j hj _ ht')).trans
  exact (div_le_self (mul_nonneg hC (div_nonneg (flatPrincipal_pos hr₀).le
    (sq_nonneg _))) (by nlinarith : 1 ≤ k^2)).trans
    (mul_le_mul_of_nonneg_left (geometry_decrease ha hr) hC)

theorem exterior_jet (ht : TwoOrders H) :
    ∃ M K : ℝ, 0 < M ∧ 1 ≤ K ∧ ∀ k : ℝ, K ≤ k → ∀ x y : Plane,
      1/4 ≤ ‖x-y‖ → ‖freesource H y k x‖ ≤ M ∧
      ∀ i, ‖dirOne (freesource H y k) x i‖ ≤ k*M := by
  obtain ⟨M,K,hM,hK,h⟩ := fixed_amplitude ht
  refine ⟨M,K,hM,hK,?_⟩
  intro k hk x y hr
  have h₀ := zero_lt_one.trans_le (hK.trans hk)
  have h₁ : 0 < ‖x-y‖ := by linarith
  refine ⟨h _ hk _ hr 0 zero_le_one,?_⟩
  intro i
  have hd : HasDerivAt (freeRay H k) (-(k:ℂ)*(hankelScale k * H 1 (k*‖x-y‖)))
      (radialDist y x) := freeRay_deriv ht h₀ h₁
  change ‖dirOne (freeRay H k ∘ radialDist y) x i‖ ≤ _
  rw [radial_composition hd.differentiableAt (dist_first h₁),hd.deriv,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_neg,Complex.norm_of_nonneg h₀.le]
  exact (mul_le_of_le_one_left (by positivity) (dist_slope h₁ i)).trans
    (mul_le_mul_of_nonneg_left (h k hk _ hr 1 le_rfl) h₀.le)

#print axioms exterior_jet
end Helmholtz.Main.Far
end
