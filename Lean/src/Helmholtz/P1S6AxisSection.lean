import Helmholtz.P1S6LocalClosure
import Helmholtz.P1S6AxisContinuation

/-! Lemma 6.2, lines 2434–2458. Class C. Source-free continuation from a single upstream section. The orientation determines the side of the section, including the reversed pullback used at a left-going patch. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))


variable {e d : E} {a b w c σ r : ℝ} {U V : Set (E × E)}

theorem section_clear (hs : M.Channel e d a b w c) (hσ : |σ| = 1)
    (hdisc : ∀ z, InStrip e d z a b w → ‖z‖ ≤ 5/2)
    (hr : r ∈ Ioo a b) (hc : IsClosed U) (hf : M.localFlow lee U V)
    (hfree : ∀ y : E × E, InStrip e d y.1 a b w → c ≤ σ * inner ℝ e y.2 → y ∉ V)
    (hempty : ∀ y : E × E, InStrip e d y.1 a b w → c ≤ σ * inner ℝ e y.2 →
      inner ℝ e y.1 = r → y ∉ U)
    {x : E × E} (hi : InStrip e d x.1 a b w)
    (hp : c ≤ σ * inner ℝ e x.2) (ho : σ*r < σ*inner ℝ e x.1) :
    x ∉ U := by
  intro hx
  have hd : ‖x.1‖ < 4 := by linarith [hdisc _ hi]
  have hchar := (hf _ hx hd (hfree x hi hp)).1
  have hp' := hp.trans (le_abs_self _)
  rw [abs_mul,hσ,one_mul] at hp'
  let s := (σ*r - σ*inner ℝ e x.1)/(2*(σ*inner ℝ e x.2))
  have hpos : 0 < 2*(σ*inner ℝ e x.2) := by linarith [hs.aperture]
  have hn : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ho.le) hpos.le
  have hσ' : σ ≠ 0 := by intro h;rw [h,abs_zero] at hσ;norm_num at hσ
  have he : inner ℝ e x.1 + 2 * inner ℝ e x.2 * s = r := by
    have hh : s * (2*(σ*inner ℝ e x.2)) = σ*r - σ*inner ℝ e x.1 :=
      div_mul_cancel₀ _ hpos.ne'
    apply mul_left_cancel₀ hσ'
    linarith
  have hpath := M.lift_segment lee hs hchar hi hp' (s:=s) (by rwa [he])
  rw [uIcc_of_ge hn] at hpath
  have hp₁ (t : ℝ) (ht : t ∈ Icc s 0) : c ≤ σ * inner ℝ e (M.frozen lee 1 0 t x).2 := by
    rwa [(hpath t ht).2.1]
  have hm := M.lift_path lee hc hf hx hn (fun t ht => hdisc _ (hpath t ht).1)
    (fun t ht => hfree _ (hpath t ht).1 (hp₁ t ht))
  have ht := left_mem_Icc.mpr hn
  exact hempty _ (hpath s ht).1 (hp₁ s ht) ((hpath s ht).2.2.trans he) hm


#print axioms section_clear
end Model
end Helmholtz.Instability.P1Flow

