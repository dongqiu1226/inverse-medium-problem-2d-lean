import NextA3Tail
import HourDPhysicalPrior
import HourAAuxiliary
import ScInsertionCap

/-! One even annular multiplier for the entire finite cover. The
auxiliary multipliers are translated balls; their plateaux include
the exact factor 2π in the physical row insertion lemma. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Set Filter FourierTransform LongChain
open scoped Real Topology ContDiff ComplexConjugate SchwartzMap
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.P1S4Actual (near Plateau)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Concentration.Shortening.Rounding (Fn)

variable {w f : Fn} {Z : Set Phase} {ρ τ T d γ s u r R : ℝ} {z p : Phase}
  {e : Symbol} {β : Plane → ℝ}

theorem Window.shrink (H : Window w f Z ρ τ T d γ s) (hu : 0 < u) (hs : u ≤ s) :
    Window w f Z ρ τ T d γ u := by
  refine ⟨H.radius,H.gap,hu,?_,?_,?_,H.test⟩
  · linarith [H.size]
  · linarith [H.box]
  exact fun x y hx hy hd => H.variation x y hx hy (hd.trans (by linarith))

theorem pad_operator (hr : 0 < r) (hR : r ≤ R) :
    ∃ (φ : Plane → ℝ) (P : ℝ → Op), SumAnnulus r R φ ∧
      SymbolOf P (complexSymbol φ) ∧ ∀ h, ‖P h‖ ≤ 1 := by
  obtain ⟨φ,hφ⟩ := annulus_exists hr hR
  obtain ⟨hs,_,_⟩ := annulus_data hr hφ
  have hn (ξ) : ‖complexSymbol φ ξ‖ ≤ 1 := by
    simpa only [complexSymbol,Complex.norm_real,Real.norm_eq_abs] using hφ.bound ξ
  obtain ⟨P,hP,hb⟩ := scaled_exists physicalFrame hs.continuous.measurable zero_le_one hn
  exact ⟨φ,P,hφ,hP,hb⟩

theorem smooth_inversion : SmoothInversion := by
  intro a hc hk
  let A : 𝓢(Plane,ℂ) := hk.toSchwartzMap hc
  have he : inverseIntegral a = (𝓕⁻ A : 𝓢(Plane,ℂ)) := by
    funext y
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',inverseIntegral]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [posPhase,smul_eq_mul,real_inner_comm ξ y] <;> rfl
  rw [he]
  refine ⟨SchwartzMap.integrable _,?_⟩
  intro ξ
  rw [HourD.direct_cyclic,← SchwartzMap.fourier_coe,fourier_fourierInv_eq]
  rfl

structure Mask (β : Plane → ℝ) (p : Plane) (s : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ β
  compact : HasCompactSupport β
  norm : ∀ ξ, |β ξ| ≤ 1
  one : ∀ ξ, dist ξ p ≤ 2*s → β ξ = 1
  outside : ∀ ξ ∈ tsupport β, dist ξ p ≤ 3*s

theorem mask_exists (hs : 0 < s) (p : Plane) : ∃ β, Mask β p s := by
  let b : ContDiffBump p := ⟨2*s,3*s,by positivity,by linarith⟩
  refine ⟨b,b.contDiff,?_,?_,?_,?_⟩
  · change IsCompact (tsupport b)
    rw [b.tsupport_eq]
    exact isCompact_closedBall _ _
  · intro ξ
    rw [abs_of_nonneg b.nonneg]
    exact b.le_one
  · exact fun ξ hx => b.one_of_mem_closedBall (Metric.mem_closedBall.mpr hx)
  intro ξ hx
  rw [b.tsupport_eq] at hx
  exact Metric.mem_closedBall.mp hx

def Mask.schwartz {v : Plane} (H : Mask β v s) : 𝓢(Plane,ℂ) :=
  (H.compact.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp H.smooth)

theorem Mask.plateau (H : Mask β p.2 s) (hs : 0 < s) (he : near e p s) :
    Plateau e (H.schwartz) (s/(2*π)) := by
  intro x ξ ζ hξ hζ
  have hx := he (x,ξ) (subset_tsupport _ hξ)
  rw [Prod.dist_eq] at hx
  have hξ' : dist ξ p.2 ≤ s := le_of_max_le_right hx
  rw [← dist_eq_norm,show 2*π*(s/(2*π)) = s by field_simp] at hζ
  have h := (dist_triangle ζ ξ p.2).trans (add_le_add hζ hξ')
  change (β ζ:ℂ) = 1
  rw [H.one ζ (by linarith),Complex.ofReal_one]

theorem Mask.radius (H : Mask β p.2 s) (hs : 0 < s) (he : near e p s)
    (hz : z ∈ tsupport (Function.uncurry e)) (hbox : 6*s ≤ boxMargin (lower d) d⁻¹ d)
    (ξ : Plane) (hξ : ξ ∈ tsupport β) : dist z.2 ξ ≤ boxMargin (lower d) d⁻¹ d := by
  have hp := he z hz
  rw [Prod.dist_eq] at hp
  have hξ' := H.outside ξ hξ
  rw [dist_comm] at hξ'
  exact (dist_triangle _ p.2 _).trans (by linarith [le_of_max_le_right hp])

end Helmholtz.Nontrapping.ShellGain.Late
end
