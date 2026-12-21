import NextA2Envelope
import HourAGraph

/-! Pull back the Fourier estimates along an arbitrary spatial map.
This separates the small h scale of quantization from the h-dependent
regularization of the coefficients. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open Helmholtz.Nontrapping.EscapeGraph
open scoped Real Topology ContDiff

def LeftControl (a : Plane → Plane → ℂ) (h B : ℝ) :=
  Continuous (Function.uncurry a) ∧
    (∀ x z, ‖a x z‖ ≤ base h B z) ∧
    ∀ x y z, ‖a y z-a x z‖ ≤ ‖x-y‖*base h B z

theorem LeftControl.mono {h B C : ℝ} {a : Plane → Plane → ℂ} (ha : LeftControl a h B)
    (hc : B ≤ C) : LeftControl a h C :=
  ⟨ha.1,fun x z => (ha.2.1 x z).trans (base_mono h hc z),fun x y z =>
    (ha.2.2 x y z).trans (mul_le_mul_of_nonneg_left (base_mono h hc z) (norm_nonneg _))⟩

def quantize (a : Plane → Plane → ℂ) (h : ℝ) (x : Plane) := physical (a x) h

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Sample (s : Plane → V) (L : ℝ) : Prop where
  cont : Continuous s
  diff : ∀ x y, ‖s y-s x‖ ≤ L*‖x-y‖

namespace Template
variable {F : V × Plane → ℂ} {s : Plane → V} {L h : ℝ}

theorem sample_cont (hf : Template F) (hs : Continuous s) (hh : 0 < h) :
    Continuous (Function.uncurry (quantize (fiber F ∘ s) h)) := by
  have he : Function.uncurry (quantize (fiber F ∘ s) h) =
      fun p : Plane × Plane => ((h^2:ℝ):ℂ)⁻¹ *
        planeProfile (fiber F (s p.1)) (h⁻¹ • p.2) := by
    ext1 p
    exact physical_scale _ hh _
  rw [he]
  have hp : Continuous (fun z : Plane × Plane => (s z.1,h⁻¹ • z.2)) :=
    (hs.comp continuous_fst).prodMk ((continuous_const (y := h⁻¹)).smul continuous_snd)
  have hc := hf.cycle_cont.comp hp
  exact continuous_const.mul hc

theorem sampled (hf : Template F) (hl : 0 ≤ L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {s : Plane → V}, Sample s L →
      ∀ {h : ℝ}, 0 < h → LeftControl (quantize (fiber F ∘ s) h) h B := by
  obtain ⟨C,hc,ha,hd⟩ := hf.fourth
  refine ⟨(1+L)*C,by positivity,?_⟩
  intro s hs h hh
  refine ⟨hf.sample_cont hs.cont hh,?_,?_⟩
  · intro x z
    exact (physical_bound hh (ha (s x)) z).trans
      (base_mono h (le_mul_of_one_le_left hc.le (le_add_of_nonneg_right hl)) z)
  intro x y z
  apply physical_bound_sub hh _ z
  intro u
  calc
    _ ≤ ‖s y-s x‖*(C*tail4 ‖u‖) := hd _ _ _
    _ ≤ ((1+L)*‖x-y‖)*(C*tail4 ‖u‖) := mul_le_mul_of_nonneg_right
      ((hs.diff x y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg _))) (mul_nonneg hc.le (tail4_pos (norm_nonneg _)).le)
    _ = _ := by ring

theorem sampled_rapid {I : Type*} {D : I → ℝ → LongChain.Op} {δ : ℝ} (hf : Template F)
    (hdr : 0 < δ) (hrep : ∀ i h, 0 < h → h < δ → ∃ s : Plane → V, Continuous s ∧
      integralRep (D i h) (fun x y => quantize (fiber F ∘ s) h x (x-y))) :
    RapidInverse D := by
  intro M hM
  obtain ⟨B,hb,hr⟩ := hf.rapid M hM
  refine ⟨B,δ,hb,hdr,?_⟩
  intro i h hh hd
  obtain ⟨s,hs,hsr⟩ := hrep i h hh hd
  have hp : Continuous (fun z : Plane × Plane => (s z.1,z.2)) :=
    (hs.comp continuous_fst).prodMk continuous_snd
  have hc := hf.cycle_cont.comp hp
  refine ⟨fun x z => planeProfile (fiber F (s x)) z,
    hc,
    fun x z => hr _ _,?_⟩
  have he : (fun x y => convolutionKernel (planeProfile (fiber F (s x))) h x y) =
      (fun x y => quantize (fiber F ∘ s) h x (x-y)) := by
    funext x y
    exact (physical_scale _ hh _).symm
  rw [he]
  exact hsr
end Template

end Helmholtz.Nontrapping.ShellGain.Arc
end
