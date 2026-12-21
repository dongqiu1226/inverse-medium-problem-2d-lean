import HourDGeometry
import HourABlock

/- The common negative Sobolev neighborhood in §4 is obtained before
   choosing a scale. On a bounded pair class a low/high split first
   gives small energy. Compactness then yields small C¹ distance. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.HourD Helmholtz.WaveWindow.Control
open Helmholtz.Data (Medium energyError)
open Helmholtz.Concentration.Virial
namespace Helmholtz.Nontrapping.ShellGain

def Priors (S : Set Medium) (s P : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, Integrable (priorDensity s (mediumProfile x y)) ∧
    (∫ z, priorDensity s (mediumProfile x y) z) ≤ P^2

theorem split_weight {s R : ℝ} (hs : 2 ≤ s) (hr : 0 < R) (f : ℂ → ℂ) (ξ : ℂ) :
    density f ξ ≤ R * negativeDensity f ξ + R⁻¹ * priorDensity s f ξ := by
  have hw := (weight_bounds ξ).1
  have hp := zero_lt_one.trans_le hw
  have hd : 0 ≤ density f ξ := sq_nonneg _
  unfold negativeDensity priorDensity
  rw [← mul_assoc,← mul_assoc,← add_mul]
  apply le_mul_of_one_le_left hd
  rcases le_total (weight ξ) R with h|h
  · exact (one_le_div hp |>.mpr h).trans (by
      rw [div_eq_mul_inv]; exact le_add_of_nonneg_right (by positivity))
  · have hb : R ≤ weight ξ ^ (2*s) := h.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hw (show 1 ≤ 2*s by linarith))
    rw [mul_comm R⁻¹,← div_eq_mul_inv _ R]
    exact ((one_le_div hr).mpr hb).trans (le_add_of_nonneg_left (by positivity))

theorem energy_cut {s P R : ℝ} {u v : Medium} (hs : 2 ≤ s) (hr : 0 < R)
    (hp : Integrable (priorDensity s (mediumProfile u v)) ∧
      (∫ z, priorDensity s (mediumProfile u v) z) ≤ P^2) :
    energyError u v ^ 2 ≤ R * negativeNorm (mediumProfile u v)^2 + R⁻¹ * P^2 := by
  obtain ⟨hi,he⟩ := medium_plancherel u v
  have hn := negative_integrable (profile_continuous u v) hi
  rw [he,negativeNorm,Real.sq_sqrt (integral_nonneg (negative_nonneg _))]
  refine (integral_mono hi ((hn.const_mul R).add (hp.1.const_mul R⁻¹))
    (split_weight hs hr _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hn.const_mul R) (hp.1.const_mul R⁻¹),integral_const_mul,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp.2 (by positivity))

theorem energy_threshold {S : Set Medium} {s P δ : ℝ}
    (hs : 2 ≤ s) (pr : Priors S s P) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ S, ∀ v ∈ S,
      negativeNorm (mediumProfile u v) < ε → energyError u v ≤ δ := by
  let R := 1 + 2*P^2/δ^2
  have hr : 0 < R := by unfold R; positivity
  refine ⟨Real.sqrt (δ^2/(2*R)),by positivity,?_⟩
  intro u hu v hv h
  have hn : 0 ≤ negativeNorm (mediumProfile u v) := Real.sqrt_nonneg _
  have h₁ := pow_le_pow_left₀ hn h.le 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at h₁
  have h₂ : R⁻¹*P^2 ≤ δ^2/2 := by
    rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ hr]
    unfold R
    field_simp
    <;> nlinarith [sq_nonneg δ]
  exact le_of_sq_le_sq (by nlinarith only [energy_cut hs hr (pr u hu v hv),h₁,h₂]) hd.le

theorem global_three {u : ℕ → Medium} {m : Plane → ℝ}
    (hm : flatOutside m (3/2)) (ht : TendsOnThree (fun i => (u i).n) m) :
    convergesC1 (fun i => (u i).n) m := by
  intro δ hδ
  filter_upwards [ht δ hδ] with i hi
  intro x
  rcases le_or_gt ‖x‖ 3 with hx|hx
  · exact hi x hx
  · have h₁ : 1 < ‖x‖ := by linarith
    have h₂ : 3/2 < ‖x‖ := by linarith
    simp [(u i).exterior x h₁.le,hm x h₂,(exterior (u i)).deriv h₁,hm.deriv h₂,hδ.le]

theorem sublimits {S : Set Medium} (geo : Geometry S) (u : ℕ → Medium) (hu : ∀ i, u i ∈ S) :
    ∃ (φ : ℕ → ℕ) (m : Plane → ℝ), StrictMono φ ∧ ContDiff ℝ 1 m ∧
      convergesC1 (fun i => (u (φ i)).n) m := by
  obtain ⟨a,B,Z,ha,hB,hS,hZ,hc⟩ := geo
  obtain ⟨φ,hφ,m,hm,ht⟩ := hc (fun i => (u i).n) (fun i => ⟨_,hu i,rfl⟩)
  exact ⟨φ,m,hφ,(hZ m hm).1.1,global_three (u := u ∘ φ) (hZ m hm).1.2.2 ht⟩

theorem same_limit {u v : ℕ → Medium} {m n : Plane → ℝ}
    (hm : Continuous m) (hn : Continuous n)
    (hu : convergesC1 (fun i => (u i).n) m) (hv : convergesC1 (fun i => (v i).n) n)
    (he : Tendsto (fun i => energyError (u i) (v i)) atTop (𝓝 0)) : m = n := by
  let f := fun x => Complex.ofRealCLM (m x-n x)
  have hc : Continuous f := Complex.ofRealCLM.continuous.comp (hm.sub hn)
  have ht (x : Plane) : Tendsto (fun i => mediumDifference (u i) (v i) x) atTop (𝓝 (f x)) :=
    (Complex.ofRealCLM.continuous.tendsto _).comp ((limit_value hu x).sub (limit_value hv x))
  have hl (δ : ℝ) (hd : 0 < δ) :
      Integrable (fun x => ‖f x‖^2) ∧ (∫ x, ‖f x‖^2) ≤ δ^2 := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds hd))
    let g := fun i => contrast (u (i+N)) (v (i+N))
    refine Helmholtz.P1S5Kernel.fatou_l2 (g := g) hc.measurable ?_ ?_
    · intro i
      have h : energyError (u (i+N)) (v (i+N)) < δ := hN _ (Nat.le_add_left N i)
      apply le_of_sq_le_sq _ hd.le
      rw [← contrast_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) h.le 2
    · filter_upwards [ae_all_iff.mpr (fun i => difference_ae (u (i+N)) (v (i+N)))] with x hx
      exact ((ht x).comp (tendsto_add_atTop_nat N)).congr hx
  let J := ∫ x, ‖f x‖^2
  have hpos : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hz : J = 0 := by
    by_contra h
    have h' := lt_of_le_of_ne hpos (Ne.symm h)
    have h₁ : J ≤ (Real.sqrt J/2)^2 := (hl _ (by positivity)).2
    nlinarith [Real.sq_sqrt hpos]
  have heq : (fun x => ‖f x‖^2) = (0 : Plane → ℝ) :=
    (Continuous.ae_eq_iff_eq volume (hc.norm.pow 2) continuous_const).mp
      ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hl 1 one_pos).1).mp hz)
  funext x
  have hx := congrFun heq x
  simpa [f,sub_eq_zero] using hx

end Helmholtz.Nontrapping.ShellGain
end
