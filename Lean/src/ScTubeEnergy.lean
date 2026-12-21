import ScTubeGeometry
import ScRealization

/-!
Lemma 4.2, lines 823–829 and 866–872. Differentiate the
actual complex L² norm squared at a spectrally localized input.
The unbounded part of the generator disappears by symmetry of
the physical graph. The remaining bounded operator is expressed
through the instantaneous commutator, not a path estimate.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {E : Ω → ℝ} {Λ σ h s : ℝ}
variable {U : ℝ → Op} {Q : Op}

theorem phase_preserves_norm
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t)) (f : Signal) (t : ℝ) :
    ‖U t f‖ = ‖f‖ := by
  have he : ∀ᵐ ξ ∂μ, ‖Φ (U t f) ξ‖ = ‖Φ f ξ‖ := by
    filter_upwards [ev t f] with ξ hξ
    rw [hξ,norm_mul,phase,Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  rw [← Φ.norm_map (U t f),← Φ.norm_map f]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

theorem in_band_graph (hq : Mult Φ (clipped E Λ) Q)
    {f : Signal} (hf : InBand Φ E Λ f) : spectralGraph Φ E f (Q f) := by
  filter_upwards [hq f,hf] with ξ he ht
  rw [he]
  by_cases hmem : |E ξ| ≤ Λ
  · simp [clipped,hmem]
  · rw [ht (lt_of_not_ge hmem),mul_zero,mul_zero]

/-- c = (iσ/h)[P,a]. The equality is on the exact graph of
P. Existence of z records the domain requirement for a x. -/
def CommutesOnGraph (P : Graph) (σ h : ℝ) (a c : Op) : Prop :=
  ∀ x y, P x y → ∃ z, P (a x) z ∧
    rate σ h • a y = rate σ h • z + c x

-- The real and complex L² inner products use separately synthesized instances.
private theorem signal_real_part (x y : Signal) :
    inner ℝ x y = (inner ℂ x y).re := by
  have h : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (inner ℂ x y).re + ‖y‖ ^ 2 :=
    @norm_add_sq ℂ _ _ _ _ x y
  linarith only [h, norm_add_sq_real x y]

theorem generator_zero {P : Graph} (hp : PositiveSA P) {u v : Signal} (hu : P u v)
    (σ h : ℝ) : inner ℝ u (rate σ h • v) = 0 := by
  have he := (hp.adjoint u v).mp hu u v hu
  have hconj : conj (inner ℂ u v) = inner ℂ u v := by
    rw [inner_conj_symm,he]
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  have hv : (inner ℂ u v).im = 0 := by linarith
  rw [signal_real_part,inner_smul_right]
  simp [rate,Complex.mul_re,Complex.mul_im,hv]

def normProduction (a b : Op) :=
  (ContinuousLinearMap.adjoint a).comp b + (ContinuousLinearMap.adjoint b).comp a

theorem production_value (a b : Op) (u : Signal) :
    (inner ℂ u (normProduction a b u)).re = 2 * inner ℝ (a u) (b u) := by
  have hc : conj (inner ℂ (a u) (b u)) = inner ℂ (b u) (a u) := by rw [inner_conj_symm]
  rw [normProduction,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,inner_add_right,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
    Complex.add_re,← hc,Complex.conj_re,
    signal_real_part]
  ring

theorem square_derivative {g : ℝ → Signal} {v : Signal} (hg : HasDerivAt g v s) :
    HasDerivAt (fun t => ‖g t‖^2) (2*inner ℝ (g s) v) s := by
  have he := hg.inner ℝ hg
  simpa only [real_inner_self_eq_norm_sq,real_inner_comm v (g s),two_mul] using he

theorem graph_production {P : Graph} (hp : PositiveSA P) {a : ℝ → Op} {b c : Op}
    (ha : HasDerivAt (fun t => (a t).restrictScalars ℝ) (b.restrictScalars ℝ) s)
    (hc : CommutesOnGraph P σ h (a s) c)
    {g : ℝ → Signal} {y : Signal} (hg : HasDerivAt g (rate σ h • y) s)
    (hy : P (g s) y) :
    HasDerivAt (fun t => ‖a t (g t)‖^2)
      (inner ℂ (g s) (normProduction (a s) (b+c) (g s))).re s := by
  obtain ⟨w,hw,he⟩ := hc _ _ hy
  have hd := ha.clm_apply hg
  have hd' : HasDerivAt (fun t => a t (g t))
      (b (g s) + rate σ h • (a s y)) s := by
    change HasDerivAt (fun t => a t (g t)) (b (g s) + a s (rate σ h • y)) s at hd
    rw [map_smul] at hd
    exact hd
  rw [he] at hd'
  rw [production_value]
  have hz := square_derivative hd'
  rw [inner_add_right,inner_add_right,generator_zero hp hw,zero_add,
    ← inner_add_right] at hz
  exact hz

theorem band_production {P : Graph} (hp : PositiveSA P)
    (rep : ∀ x y, P x y ↔ spectralGraph Φ E x y)
    (ev : ∀ t, Mult Φ (phase E (σ*t) h) (U t))
    (clip : Mult Φ (clipped E Λ) Q) (hΛ : 0 ≤ Λ)
    {a : ℝ → Op} {b c : Op}
    (ha : HasDerivAt (fun t => (a t).restrictScalars ℝ) (b.restrictScalars ℝ) s)
    (hc : CommutesOnGraph P σ h (a s) c)
    {f : Signal} (hf : InBand Φ E Λ f) :
    HasDerivAt (fun t => ‖a t (U t f)‖^2)
      (inner ℂ (U s f) (normProduction (a s) (b+c) (U s f))).re s := by
  obtain ⟨_,he,hd⟩ := band_evolves ev clip hΛ hf s
  rw [he] at hd
  exact graph_production hp ha hc hd
    ((rep _ _).mpr (in_band_graph clip (evolution_preserves_band ev hf s)))

#print axioms phase_preserves_norm
#print axioms in_band_graph
#print axioms generator_zero
#print axioms production_value
#print axioms square_derivative
#print axioms graph_production
#print axioms band_production

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
