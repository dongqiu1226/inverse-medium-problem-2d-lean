import HourPolarJump
import HourDOff

/- Lemma 4.3. Unlike the application in 4.7, χ is not identically
one near E. Subtract χ(E), take the divided difference in spectral
coordinates and prove that the correction has zero jump. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Real Topology ContDiff InnerProduct ComplexConjugate
open Helmholtz.P1S4Profile (Profile)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Coordinates μ} {p : Ω → ℝ} {χ «ω» : ℝ → ℝ}
    {Λ h E T : ℝ} {P Q H : Op} {U : ℝ → Op}

def quotient (χ : ℝ → ℝ) (E s : ℝ) : ℂ := ((χ E - χ s)/(s-E):ℝ)

theorem quotient_bound (hc : Profile χ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ E s, ‖quotient χ E s‖ ≤ D := by
  have hd := hc.smooth.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := hc.compact.exists_bound_of_continuousOn hd.continuousOn
  have h (x : ℝ) : ‖fderiv ℝ χ x‖ ≤ |C| := by
    by_cases he : fderiv ℝ χ x = 0
    · rw [he,norm_zero];exact abs_nonneg _
    exact (hC x (tsupport_fderiv_subset ℝ (subset_tsupport _ he))).trans (le_abs_self _)
  refine ⟨|C|,abs_nonneg _,fun E s => ?_⟩
  by_cases hs : s = E
  · simp [quotient,hs]
  have hx := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hc.smooth.differentiable (by simp) x) (fun x _ => h x) (mem_univ E) (mem_univ s)
  rw [quotient,Complex.norm_real,Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs))]
  simpa only [Real.norm_eq_abs,abs_sub_comm] using hx

theorem quotient_identity (χ : ℝ → ℝ) (E s : ℝ) :
    (χ E:ℂ) - χ s + (E:ℂ)*quotient χ E s = (s:ℂ)*quotient χ E s := by
  by_cases he : s = E
  · subst s; simp [quotient]
  have hn : (s:ℂ) - E ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  unfold quotient
  push_cast
  field_simp
  <;> ring

theorem quotient_graph (onto : Function.Surjective Φ) (hp : Measurable p)
    (hH : Mult Φ (fun ξ => (χ (p ξ):ℂ)) H) (hc : Profile χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ E, ∃ R : Op, ‖R‖ ≤ D ∧ SymmetricMap R ∧
      ∀ f, spectralGraph Φ p (R f) ((χ E:ℂ) • f - H f + (E:ℂ) • R f) := by
  obtain ⟨D,hD,hb⟩ := quotient_bound hc
  refine ⟨D,hD,fun E => ?_⟩
  have hm : Measurable (fun ξ => quotient χ E (p ξ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_const.sub (hc.smooth.continuous.measurable.comp hp)).div (hp.sub measurable_const))
  obtain ⟨R,hR,hr⟩ := spectral_multiplier Φ onto hm hD (fun ξ => hb E (p ξ))
  refine ⟨R,hR,symmetric_multiplier hr (by intro x; simp [quotient]),fun f => ?_⟩
  unfold spectralGraph
  rw [map_add,map_sub,map_smul,map_smul]
  filter_upwards [hr f,hH f,Lp.coeFn_smul (χ E:ℂ) (Φ f),
    Lp.coeFn_sub ((χ E:ℂ) • Φ f) (Φ (H f)),Lp.coeFn_smul (E:ℂ) (Φ (R f)),
    Lp.coeFn_add ((χ E:ℂ) • Φ f-Φ (H f)) ((E:ℂ) • Φ (R f))] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₆,Pi.add_apply,h₄,Pi.sub_apply,h₅,Pi.smul_apply,h₃,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,h₁,h₂]
  linear_combination Φ f ξ * quotient_identity χ E (p ξ)

theorem full_graph {G : Graph} (hG : PositiveSA G)
    (onto : Function.Surjective Φ) (hp : Measurable p)
    (rep : ∀ x y, G x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (mask : Mult Φ (energyMask p Λ) P) (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hH : Mult Φ (fun ξ => (χ (p ξ):ℂ)) H) (hc : Profile χ)
    (hs : ∀ s, Λ < |s| → χ s = 0)
    (hw : ContDiff ℝ 1 «ω») (h0 : «ω» 0 = 1) (ht : «ω» T = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ E, ∃ R : Op, ‖R‖ ≤ D ∧ SymmetricMap R ∧
      ∀ f, let u := halfResolvent U h E T «ω» (H f) + R f
           G u ((χ E:ℂ) • f + cutoffSource U h E T «ω» (H f) + (E:ℂ) • u) := by
  obtain ⟨D,hD,hquot⟩ := quotient_graph onto hp hH hc
  refine ⟨D,hD,fun E => ?_⟩
  obtain ⟨R,hR,hr,hq⟩ := hquot E
  refine ⟨R,hR,hr,fun f => ?_⟩
  have hband := window_band hH (fun ξ he => by rw [hs _ he,Complex.ofReal_zero]) f
  have hj := truncated_graph rep ev mask clip hΛ hband hw h0 ht E
  have hg := graph_add hG hj ((rep _ _).mpr (hq f))
  dsimp only
  rw [smul_add]
  convert hg using 1
  abel

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
