import HourComplement
import ScFilterBump

/- The global terminal cutoff need not fit into the observation
disk. Restrict only its left variable. Left quantization makes
this exact at every point at which the symbol is unchanged. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology Real InnerProduct
open Helmholtz.P1S4Actual (Pure fixedRow lift)
open Helmholtz.P1S4Rows (series value)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.HourD (Operators BoundedCuts)
open Helmholtz.Direct.Cut (Synthesis)
variable {B L : Symbol} {h S k₀ C E A F a b : ℝ}
    {D : Operators} {G : Set (Plane → ℝ)} {m : Plane → ℝ}

def trim (l : Plane → ℝ) (B : Symbol) : Symbol := fun x ξ => l x * B x ξ

theorem disk_symbol (hb : Pure B) (hs : 5 ≤ S) :
    ∃ L : Symbol, Pure L ∧ (∀ x ∈ footprint L, ‖x‖+1 ≤ S) ∧
      ∀ h > 0, ∀ x : Plane, ‖x‖ ≤ 2 → fixedRow L h x = fixedRow B h x := by
  obtain ⟨l,hl⟩ := plateau_exists (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<4)
  have hp : Pure (trim l B) := by
    have he : Function.uncurry (trim l B) = (l ∘ Prod.fst) * Function.uncurry B := rfl
    constructor
    · rw [he]
      exact (hl.1.comp contDiff_fst).mul hb.smooth
    · rw [he]
      exact hb.compact.mul_left
  refine ⟨_,hp,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have ht : tsupport (Function.uncurry (trim l B)) ⊆ {z : Plane × Plane | ‖z.1‖ ≤ 4} := by
      apply closure_minimal _ (isClosed_le continuous_fst.norm continuous_const)
      intro p h
      by_contra hn
      have hu : 4 ≤ ‖p.1‖ := le_of_not_ge hn
      exact h (by simp [Function.uncurry,trim,hl.2.2.2.2 _ hu])
    have hv : ‖z.1‖ ≤ 4 := ht hz
    linarith
  intro s hh x hx
  apply ext_inner_right ℂ
  intro f
  rw [hp.pairs hh,hb.pairs hh]
  simp only [series,value,lift,trim,hl.2.2.2.1 x (by linarith),one_mul]

theorem observed_eq (w : Weights m) (V : ℝ → Synthesis) {x : Plane}
    (he : fixedRow L h x = fixedRow B h x) :
    observed w h V S L E x = observed w h V S B E x := by
  simp only [observed,compactRow,he]

theorem observed_size (ha : 0 < a) (hab : a ≤ b) (hb : Pure B) (hF : 0 ≤ F)
    (hc : BoundedCuts D G S k₀ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h > 0, h ≤ a → k₀ ≤ a/h →
      ∀ m ∈ G, ∀ w : Weights m, ‖w.T‖ ≤ F →
        ∀ E ∈ Icc (a^2) (b^2), ∀ x, ‖observed w h (D.V m) S B E x‖ ≤ C/h := by
  obtain ⟨X,hX,hx⟩ := hb.row_norm
  have hA := hc.nonneg
  refine ⟨2*π*A*F*X,by positivity,?_⟩
  intro s hh hu hk m hm w hw E he x
  have hq := (wave_range ha hh hab he).1
  have hv := hc.synthesis m hm _ (hk.trans hq)
  have ht : 1 ≤ Real.sqrt E/s := ((one_le_div hh).mpr hu).trans hq
  have hr := hv.trans (div_le_self hA (Real.one_le_sqrt.mpr ht))
  rw [observed,traceRow,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
  refine (mul_le_mul_of_nonneg_left ((le_opNorm _ _).trans
    (mul_le_mul (by rw [adjoint.norm_map];exact hr)
      ((w.T.le_opNorm _).trans (mul_le_mul hw
        ((compact_norm S B s x).trans (hx s hh x)) (norm_nonneg _) hF))
        (norm_nonneg _) hA)) (by positivity)).trans_eq ?_
  ring
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
