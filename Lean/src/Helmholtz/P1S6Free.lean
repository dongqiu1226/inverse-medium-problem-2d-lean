import Helmholtz.P1S6Plane
import Helmholtz.P1S6Jump
import Helmholtz.P1S6Pair

/-! Section 6, lines 2281–2295, 2489–2508, C. Free jump and HS
normalization on a compact spatial domain with the true arc measure. -/
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {ι Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (p : C(Ω,ℂ)) (k : ℝ)

def incident := herglotz μ ((incidence k).comp p)

theorem incident_ae (g : Waves arc) :
    (incident μ p k g : Ω → ℂ) =ᵐ[μ] fun x => ∫ t, planePhase k (p x) t * g t ∂arc := by
  filter_upwards [herglotz_ae μ ((incidence k).comp p) g] with x hx
  exact hx.trans (incidence_integral k (p x) g)

theorem incident_columns (b : HilbertBasis ι ℂ (Waves arc)) :
    ∃ I : Columns ι (Waves μ), includeHS b I = incident μ p k ∧
      ‖I‖^2 = μ.real univ * (2*π) := by
  have : Countable ι := basis_countable b
  obtain ⟨I,he,hv⟩ := herglotz_lift μ ((incidence k).comp p) b
  refine ⟨I,he,hv.trans ?_⟩
  simp only [ContinuousMap.comp_apply,incidence_norm,integral_const,smul_eq_mul]

/-- The first term can have a diagonal singularity. For the scaled
outgoing free inverse K is −k² Y₀/4. -/
def outgoing (K : Ω → Ω → ℝ) (x y : Ω) :=
  (K x y:ℂ) + Complex.I * (k:ℂ)^2 / 4 * Bessel.J 0 (k*‖p x-p y‖)

theorem free_jump (hd : DenseRange (embed μ)) {K : Ω → Ω → ℝ}
    (hk : Integrable (Function.uncurry K) (μ.prod μ)) (hs : ∀ x y, K x y = K y x)
    {G : Waves μ →L[ℂ] Waves μ} (hg : Represents μ G (outgoing p k K)) :
    G - G† = ((k:ℂ)^2 * gamma) • (incident μ p k ∘L (incident μ p k)†) := by
  let z := (k:ℂ)^2 * gamma / 2
  have hz : conj z = -z := by
    have hγ : conj gamma = -gamma := gamma_star
    have hz' : z = Complex.ofReal (k^2/2) * gamma := by unfold z; push_cast; ring
    rw [hz',map_mul,Complex.conj_ofReal,hγ,mul_neg]
  have he : outgoing p k K = fun x y =>
      (K x y:ℂ) + z * inner ℂ (incidence k (p x)) (incidence k (p y)) := by
    funext x y
    rw [outgoing,incidence_gram]
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold z gamma
    push_cast
    field_simp
  rw [he] at hg
  have hr := gram_jump ((incidence k).comp p) z (K := fun x y => (K x y:ℂ))
    hd hz hk.ofReal (fun x y => by rw [Complex.conj_ofReal,hs]) hg
  rw [show 2*z=(k:ℂ)^2*gamma by unfold z; ring] at hr
  exact hr

#print axioms incident_ae
#print axioms incident_columns
#print axioms free_jump
end Helmholtz.Instability.P1HS
