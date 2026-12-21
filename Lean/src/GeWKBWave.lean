import GeWKBProduct

/-!
Lemma 5.2, line 1527. Classification C.
Use the actual phase kφ+π/4 and the normalization 1/(ik).
The second derivative contains the signed eikonal term.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

def pulse (φ : ScalarField) (k : ℝ) (x : Plane) := PhaseLift.wave (k*φ x+π/4)
def mix (k a c : ℝ) := (a:ℂ) + (c:ℂ)/(Complex.I*(k:ℂ))
def combination (a c : ScalarField) (k : ℝ) (x : Plane) := mix k (a x) (c x)

variable {φ a c : ScalarField} {x : Plane} {k : ℝ}

theorem pulse_jet (h : LocalC φ x) (k : ℝ) (i : Fin 2) :
    JetAtZero (pulse φ k ∘ lineAxis x i)
      (pulse φ k x * (freq k * ((dirOne φ x i : ℝ) : ℂ)))
      (pulse φ k x * ((freq k * ((dirOne φ x i : ℝ) : ℂ))^2 + freq k * ((dirTwo φ x i : ℝ) : ℂ))) := by
  have hh := ((((h.axis_jet i).embed.mult (freq k)).addRight
    (((π/4:ℝ):ℂ)*Complex.I))).exp
  have he (z : Plane) :
      freq k * (φ z:ℂ) + ((π/4:ℝ):ℂ)*Complex.I =
      ((k*φ z+π/4 : ℝ):ℂ)*Complex.I := by
    unfold freq
    push_cast
    ring
  simp only [Function.comp_apply,he,lineAxis_zero] at hh
  exact hh

theorem combination_jet (ha : LocalC a x) (hc : LocalC c x) (k : ℝ) (i : Fin 2) :
    JetAtZero (combination a c k ∘ lineAxis x i)
      (mix k (dirOne a x i) (dirOne c x i))
      (mix k (dirTwo a x i) (dirTwo c x i)) := by
  have hh := (ha.axis_jet i).embed.add
    ((hc.axis_jet i).embed.mult ((Complex.I * (k:ℂ))⁻¹))
  simpa only [Function.comp_def,combination,mix,div_eq_inv_mul] using hh

theorem LocalC.wave (hp : LocalC φ x) (ha : LocalC a x) (hc : LocalC c x) (k : ℝ) :
    LocalC (ansatz φ a c k) x := by
  filter_upwards [hp,ha,hc] with z hφ ha' hc'
  unfold ansatz PhaseLift.Single.wkb PhaseLift.wave
  simp only [div_eq_mul_inv]
  have lift (g : Plane → ℝ) (hg : ContDiffAt ℝ 2 g z) :
      ContDiffAt ℝ 2 (fun w ↦ (g w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hg
  exact (((lift _ ((contDiffAt_const.mul hφ).add contDiffAt_const)).mul
    contDiffAt_const).cexp).mul ((lift a ha').add ((lift c hc').mul contDiffAt_const))

theorem ansatz_val (φ a c : ScalarField) (k : ℝ) (x : Plane) :
    ansatz φ a c k x = pulse φ k x * mix k (a x) (c x) := rfl

theorem JetAtZero.second_unique {f : ℝ → ℂ} {a b c d : ℂ}
    (h : JetAtZero f a b) (g : JetAtZero f c d) : b = d := h.2.2.unique g.2.2

theorem JetAtZero.first_unique {f : ℝ → ℂ} {a b c d : ℂ}
    (h : JetAtZero f a b) (g : JetAtZero f c d) : a = c := h.2.1.unique g.2.1

#print axioms pulse_jet
#print axioms combination_jet
#print axioms LocalC.wave
#print axioms ansatz_val
#print axioms JetAtZero.second_unique
#print axioms JetAtZero.first_unique
end Helmholtz.Paper.WKB
end
