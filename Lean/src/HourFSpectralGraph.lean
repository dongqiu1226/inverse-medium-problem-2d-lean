import HourFSpectralMap

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.P1S4Spectrum (Interval Symbol coordinate)

/-! Both versions of the weighted plane graph use precisely the
Fourier transform on L² and the scale 2π h. The equivalence holds on
the full maximal domain. No dense test set is substituted for it. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Coordinates μ}
    {p : Ω → ℝ} {a : Plane → ℝ} {h : ℝ} {J : Op}

theorem scaled_energy (h : ℝ) (ξ : Plane) :
    ‖scaled h ξ‖^2 = Helmholtz.P1S4Resolvent.energy h ξ := by
  rw [scaled,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

theorem free_graph_fourier (h : ℝ) (x y : Signal) :
    free h x y ↔ Helmholtz.P1S4Resolvent.Laplacian h x y := by
  change (∀ᵐ ξ ∂volume, (𝓕 y : Signal) ξ = ((‖scaled h ξ‖^2:ℝ):ℂ) * (𝓕 x : Signal) ξ) ↔ _
  unfold Helmholtz.P1S4Resolvent.Laplacian
  simp only [scaled_energy,eq_comm]

theorem physical_graph (w : Weights a) (ha : ∀ x, 0 < a x) (h : ℝ) (x y : Signal) :
    Helmholtz.P1S4Resolvent.Graph a h x y ↔ operator w h x y := by
  rw [operator,sandwich,free_graph_fourier]
  constructor
  · rintro ⟨u,v,hx,hy,hg⟩
    have he : x = w.T u := by
      apply Lp.ext
      filter_upwards [hx,w.root u] with z hz hz'
      exact hz.trans hz'.symm
    have he' : v = w.T y := by
      apply Lp.ext
      filter_upwards [hy,w.root y] with z hz hz'
      exact hz.trans hz'.symm
    rwa [he,inverse_root w ha,← he']
  intro hg
  refine ⟨w.B x,w.T y,?_,w.root y,hg⟩
  have hh := w.root (w.B x)
  rwa [root_inverse w ha] at hh

namespace SpectralMap

def index (hp₀ : ∀ ξ, 0 ≤ p ξ) (ξ : Ω) : ↑Helmholtz.P1S4Spectrum.Interval :=
  ⟨(1 + p ξ)⁻¹,inv_nonneg.mpr (by linarith [hp₀ ξ]),inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (hp₀ ξ))⟩

theorem measurable_index (hp : Measurable p) (hp₀ : ∀ ξ, 0 ≤ p ξ) :
    Measurable (index hp₀) :=
  by
    let r : ℝ → ↑Helmholtz.P1S4Spectrum.Interval := fun x => ⟨(1 + max 0 x)⁻¹,
      inv_nonneg.mpr (by linarith [le_max_left (0:ℝ) x]),
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (le_max_left _ _))⟩
    have hc : Continuous r :=
      (((continuous_const (y:=(1:ℝ))).add ((continuous_const (y := (0:ℝ))).max continuous_id)).inv₀
        (fun x => ne_of_gt (show 0 < 1 + max 0 x by positivity))).subtype_mk _
    have he : index hp₀ = r ∘ p := by
      funext ξ
      apply Subtype.ext
      simp [r,index,max_eq_right (hp₀ ξ)]
    rw [he]
    exact hc.measurable.comp hp

theorem coordinate_index (hp₀ : ∀ ξ, 0 ≤ p ξ) (ξ : Ω) :
    coordinate (index hp₀ ξ) = ((1:ℂ) + (p ξ:ℂ))⁻¹ := by
  simp [coordinate,index]

theorem eval_index (hp₀ : ∀ ξ, 0 ≤ p ξ) (ξ : Ω) :
    Helmholtz.P1S4Calculus.energy (coordinate (index hp₀ ξ)) = p ξ := by
  change (((1 + p ξ)⁻¹ : ℝ) : ℂ).re⁻¹ - 1 = p ξ
  rw [Complex.ofReal_re,inv_inv,add_sub_cancel_left]

theorem reciprocal_graph (hp₀ : ∀ ξ, 0 ≤ p ξ)
    (hJ : Mult Φ (fun ξ => coordinate (index hp₀ ξ)) J) (f g : Signal) :
    spectralGraph Φ p g (f-g) ↔ J f = g := by
  have key (ξ : Ω) : (1:ℂ) + (p ξ:ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + p ξ ≠ 0 from ne_of_gt (by linarith [hp₀ ξ]))
  constructor
  · intro hg
    apply Φ.injective
    apply Lp.ext
    filter_upwards [hg,hJ f,Lp.coeFn_sub (Φ f) (Φ g)] with ξ he h₁ h₂
    rw [map_sub,h₂,Pi.sub_apply] at he
    rw [h₁,coordinate_index,inv_mul_eq_iff_eq_mul₀ (key ξ),add_mul,one_mul]
    exact (sub_eq_iff_eq_add'.mp he)
  intro he
  subst g
  unfold spectralGraph
  rw [map_sub]
  filter_upwards [hJ f,Lp.coeFn_sub (Φ f) (Φ (J f))] with ξ h₁ h₂
  rw [h₂,Pi.sub_apply,sub_eq_iff_eq_add']
  have hh : (1 + (p ξ:ℂ)) * Φ (J f) ξ = Φ f ξ := by
    rw [h₁,coordinate_index,mul_inv_cancel_left₀ (key ξ)]
  rw [add_mul,one_mul] at hh
  exact hh.symm

theorem actual_resolvent (w : Weights a) (ha : ∀ x, 0 < a x)
    (onto : Function.Surjective Φ) (hp : Measurable p) (hp₀ : ∀ ξ, 0 ≤ p ξ)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y) :
    Helmholtz.P1S4Resolvent.resolvent a h =
      act onto (measurable_index hp hp₀) coordinate := by
  let T := act onto (measurable_index hp hp₀) coordinate
  have ht : Helmholtz.P1S4Resolvent.IsResolvent a h T := by
    intro f g
    rw [physical_graph w ha,rep]
    exact reciprocal_graph hp₀ (action onto (measurable_index hp hp₀) coordinate) _ _
  have hex : ∃ J, Helmholtz.P1S4Resolvent.IsResolvent a h J := ⟨T,ht⟩
  rw [Helmholtz.P1S4Resolvent.resolvent,dif_pos hex]
  apply ContinuousLinearMap.ext
  intro f
  exact (hex.choose_spec f _).mp ((ht f _).mpr rfl)

end SpectralMap

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
