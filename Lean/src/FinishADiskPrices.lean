import FinishADiskSmall

/-! Polynomial derivative bounds for the two summands, with a
single choice of representatives at every order. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProduct Real
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Pair Represents Smoothing)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.HourD (Operators)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.WaveWindow.Control (Eligible)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ η «ω» : ℝ → ℝ} {a b R S d k₀ A h E T : ℝ}

theorem density_size (H : Profile χ) :
    ∃ L : ℝ, 0 < L ∧ ∀ h > (0:ℝ), ∀ E : ℝ,
      ‖(χ E:ℂ) • densityMap h‖ ≤ L*(h^2)⁻¹ := by
  obtain ⟨t,ht⟩ := H.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport H.compact.norm
  let I := ContinuousLinearMap.id ℂ CircleL2
  refine ⟨1+‖χ t‖*‖I‖/2,by positivity,?_⟩
  intro h hh E
  rw [densityMap,norm_smul,norm_smul,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*h^2)]
  calc
    _ ≤ ‖χ t‖*((2*h^2)⁻¹*‖I‖) := mul_le_mul_of_nonneg_right (ht E) (by positivity)
    _ = (‖χ t‖*‖I‖/2)*(h^2)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem response_size (H : Profile χ) (c : Clock «ω» T) (m : ℝ → Plane → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ h > (0:ℝ), h ≤ 1 → ∀ E : ℝ,
      ‖transformed m χ «ω» h E‖ ≤ L*(h^2)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := P1S4Calculus.norm_bound H.smooth.continuous H.compact
  let U := ∫ t, ‖«ω» t‖*C
  have hU : 0 ≤ U := integral_nonneg fun _ => by positivity
  refine ⟨1+U/(2*π),by positivity,?_⟩
  intro h hh hu E
  let J := P1S4Resolvent.resolvent (m h) h
  have hf : ‖response J χ «ω» h E‖ ≤ U := by
    refine norm_integral_le_of_norm_le
      ((c.smooth.continuous.integrable_of_hasCompactSupport c.compact).norm.mul_const C) ?_
    filter_upwards with t
    rw [driven,oscillate,norm_smul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
      Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hb _ _ _) (norm_nonneg _)
  rw [transformed,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*h)]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
  calc
    _ = U/(2*π)*h⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one)
      ((inv_le_inv₀ hh (sq_pos_of_pos hh)).mpr (by nlinarith)) (by positivity) (by positivity)

theorem difference_jets (e : Interior) (q : Homogeneous)
    (P : Physics Y G D S k₀ A d) (hr : 0 < R)
    (hs : 2*R < S) (hm : Smoothing m) (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ G)
    (u : Energy χ a b) (c : Clock «ω» T) (g : Profile η) :
    let W := fun h E => difference D R m η χ «ω» h (clip a b E)
    P1S4Mean.Jets W (b^2) ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E, |E| ≤ b^2 →
      Continuous (W h E) ∧ Represents (residual D R m η χ «ω» h (clip a b E)) (W h E) := by
  have mem := clip_mem u.pos u.order
  obtain ⟨_,_,hu⟩ := source_budget e hr hm g 0
  obtain ⟨_,_,hv⟩ := channel_budget q P hr hs hm hg u.pos u.order 0
  have hsmooth : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E,
      ContDiff ℝ ∞ (difference D R m η χ «ω» h (clip a b E)) ∧
      Represents (residual D R m η χ «ω» h (clip a b E))
        (difference D R m η χ «ω» h (clip a b E)) := by
    filter_upwards [hu,hv] with h h₁ h₂ E
    have h₃ := h₂ _ (mem E)
    exact ⟨(h₃.smooth _).sub (h₁.smooth _),sub_action (h₃.action _) (h₁.action _)⟩
  refine ⟨⟨hsmooth.mono (fun _ hh E _ => (hh E).1),?_⟩,
    hsmooth.mono fun _ hh E _ => ⟨(hh E).1.continuous,(hh E).2⟩⟩
  intro j
  obtain ⟨X,hX,hx⟩ := channel_budget q P hr hs hm hg u.pos u.order j
  obtain ⟨Z,hZ,hz⟩ := source_budget e hr hm g j
  obtain ⟨B,hB,h₁⟩ := density_size u.profile
  obtain ⟨C,hC,h₂⟩ := response_size u.profile c m
  have hj : 0 ≤ P1S4Sandwich.comb j := by unfold P1S4Sandwich.comb; positivity
  refine ⟨j+4,1+P1S4Sandwich.comb j*(B*X*X+C*Z*Z),by positivity,?_⟩
  filter_upwards [hx,hz,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with h h₃ h₄ hh h₅ E _ p
  have hp : 0 < h := hh
  let v := clip a b E
  have hc := h₃ v (mem E)
  have hd := hc.smooth ((χ v:ℂ) • densityMap h)
  have hf := h₄.smooth (transformed m χ «ω» h v)
  rw [difference,iteratedFDeriv_sub (contDiff_infty.mp hd j) (contDiff_infty.mp hf j),
    Pi.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((hc.bound hp hX _ p).trans (mul_le_mul_of_nonneg_right (h₁ h hp v) (by positivity)))
    ((h₄.bound hp hZ _ p).trans (mul_le_mul_of_nonneg_right (h₂ h hp (le_of_lt h₅) v)
      (by positivity)))).trans ?_)
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (by positivity))
  rw [show j+4 = 2+(j+2) by omega,pow_add h 2]
  field_simp
  <;> ring

#print axioms difference_jets
end Helmholtz.Main.Evaluation
end
