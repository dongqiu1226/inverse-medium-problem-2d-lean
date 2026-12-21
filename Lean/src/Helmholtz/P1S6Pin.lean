import Helmholtz.P1S6Word
import Helmholtz.P1S6Extend

/-! Lemma 6.3, lines 2513–2555. Class C. Locality of all momentum derivatives on a fixed parameter slice, including the endpoints b=±N^{-3}. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Filter
open scoped Topology

def pin (b : ℝ) (x : E × E) : Phase E := (x.1,x.2,b)

theorem pin_jet (b : ℝ) (x : E × E) : HasFDerivAt (pin b) embed x := by
  have hh := (embed (E:=E)).hasFDerivAt (x:=x)
  have he : pin b (E:=E) = fun y => embed y + ((0:E),(0:E),b) := by
    funext y
    change (y.1,y.2,b) = (y.1,y.2,(0:ℝ)) + ((0:E),(0:E),b)
    ext <;> simp
  rw [he]
  exact hh.add_const _

theorem pin_cont (b : ℝ) : Continuous (pin (E:=E) b) :=
  continuous_iff_continuousAt.mpr fun x => (pin_jet b x).continuousAt

theorem pin_local {a : Phase E → F} {x : E × E} {b : ℝ}
    (h : ∀ᶠ y in 𝓝 x, a (pin b y) = 0) (v : E × E) :
    fderiv ℝ a (pin b x) (embed v) = 0 := by
  by_cases ha : DifferentiableAt ℝ a (pin b x)
  · have hc := ha.hasFDerivAt.comp x (pin_jet b x)
    have he : (fun _ => (0:F)) =ᶠ[𝓝 x] a ∘ pin b := h.mono fun y hy => hy.symm
    have hz := (hc.congr_of_eventuallyEq he).unique (hasFDerivAt_const 0 x)
    exact DFunLike.congr_fun hz v
  rw [fderiv_zero_of_not_differentiableAt ha]
  rfl

theorem word_local {a : Phase E → F} {x : E × E} {b : ℝ}
    (h : ∀ᶠ y in 𝓝 x, a (pin b y) = 0) (l : List (Phase E)) (hl : ∀ v ∈ l, par v = 0) :
    word l a (pin b x) = 0 := by
  induction l generalizing x with
  | nil => exact h.self_of_nhds
  | cons v l ih =>
    have hp := hl v (List.mem_cons_self)
    have hh : ∀ᶠ y in 𝓝 x, word l a (pin b y) = 0 := by
      filter_upwards [eventually_eventually_nhds.mpr h] with y hy
      exact ih hy (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    have he : v = embed (project v) := by
      rcases v with ⟨z,w,b'⟩
      change b' = 0 at hp
      subst b'
      rfl
    rw [word,he]
    exact pin_local hh _

#print axioms pin
#print axioms pin_jet
#print axioms pin_cont
#print axioms pin_local
#print axioms word_local
end Helmholtz.Instability.P1Flow

