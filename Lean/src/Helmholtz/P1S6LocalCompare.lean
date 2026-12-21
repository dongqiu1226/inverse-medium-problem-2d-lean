import Helmholtz.P1S6WaveDiff
import Helmholtz.P1S6AxisSection
import Helmholtz.P1S6ResolventFlow

/-! Lemma 6.2, lines 2310–2332. Class C. Two weak fields with identical local sources and upstream silence coincide microlocally in the selected cone, on both sides of the source patch. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


open TestSpace
variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))
  {t : ℕ → ℝ} {u v g f : ℕ → Waves area} {A : Op ℂ LocalOp}
  {e d : ℂ} {a b w c σ r : ℝ}

theorem strip_open (e d : ℂ) (a b w : ℝ) : IsOpen {z | InStrip e d z a b w} := by
  have h₁ : Continuous (fun z : ℂ => inner ℝ e z) := by fun_prop
  have h₂ : Continuous (fun z : ℂ => |inner ℝ d z|) := by fun_prop
  exact (isOpen_Ioo.preimage h₁).inter (isOpen_lt h₂ continuous_const)

theorem compare (bg : M.Background) (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1)
    (ha : StrictAnti t) (hl : Tendsto t atTop (𝓝 0))
    (hp : LocalPrinciple A lee) (hL : Localization A)
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) (hr : r ∈ Ioo a b)
    (hdisc : ∀ z, InStrip e d z a b w → ‖z‖ ≤ 5/2)
    (hu : Moderate t u) (hv : Moderate t v) (hf : Moderate t f) (hg : Moderate t g)
    (he : ∀ i, Weak insertTest (freeDifferential (t i)) (baseOp area coordinates M) (u i) (f i))
    (he' : ∀ i, Weak insertTest (freeDifferential (t i)) (baseOp area coordinates M) (v i) (g i))
    (hsrc : ∀ i, ∀ᵐ z ∂area, InStrip e d (coordinates z) a b w → f i z = g i z)
    (hs₀ : ∀ y : ℂ × ℂ, InStrip e d y.1 a b w → c ≤ σ * inner ℝ e y.2 →
      inner ℝ e y.1 = r → y ∉ WF A t u ∧ y ∉ WF A t v)
    {x : ℂ × ℂ} (hi : InStrip e d x.1 a b w) (hx : c ≤ σ * inner ℝ e x.2)
    (ho : σ*r < σ*inner ℝ e x.1) : x ∉ WF A t (fun i => u i - v i) := by
  have h₁ := hu.sub hv ht ht'
  have h₂ := hf.sub hg ht ht'
  have h₃ := hp M (fun z => by linarith [(bg.range z).1]) t ht ha hl _ _ h₁ h₂ (by
    intro i φ
    rw [inner_sub_right,inner_sub_right,he i φ,he' i φ])
  refine M.section_clear lee hs hσ hdisc hr (closed_WF _ _ _) h₃ ?_ ?_ hi hx ho
  · intro y hy _
    have hd : ‖y.1‖ < 4 := by linarith [hdisc _ hy]
    apply (hL t ht ha hl _ h₂ y hd).mpr
    refine silent_on (strip_open e d a b w) hy ?_
    intro i
    filter_upwards [Lp.coeFn_sub (f i) (g i),hsrc i] with z hz heq
    intro hz'
    rw [hz,Pi.sub_apply,heq hz',sub_self]
  intro y hy hc heq hw
  have hd : ‖y.1‖ < 4 := by linarith [hdisc _ hy]
  exact (wf_sub ht ht' ha hl hL hu hv hd hw).elim (hs₀ y hy hc heq).1 (hs₀ y hy hc heq).2


#print axioms strip_open
#print axioms compare
end Cone
end Helmholtz.Instability.P1HS

