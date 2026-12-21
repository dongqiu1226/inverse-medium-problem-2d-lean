import Helmholtz.P1S6AxisTurn
import Helmholtz.P1S6ChannelBuild

/-! Lemma 6.2, lines 2221–2237, 2391–2401. Class C. Physical Cartesian coordinates on the complex plane. The two signed half turns yield the stated pullbacks and the transverse momentum gap has an explicit constant. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))


open Real
open scoped ComplexConjugate
variable {a b w W l c σ δ : ℝ}

theorem horizontal (z : ℂ) : inner ℝ (1:ℂ) z = z.re := by simp [Complex.inner]

theorem vertical (z : ℂ) : inner ℝ Complex.I z = z.im := by simp [Complex.inner]

theorem cartesian (z : ℂ) : z.re^2 + z.im^2 = ‖z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem planar_chart
    (hv : ∀ z : ℂ, z.re ∈ Ioo a b → |z.im| < W → 1 + M.r z = 1/cosh (l*z.im)^2) :
    M.Chart 1 Complex.I a b W l := by
  refine ⟨Complex.norm_I,fun z => ?_,fun z hz => ?_⟩
  · rw [horizontal,vertical,cartesian]
  simp only [InStrip,horizontal,vertical] at hz ⊢
  exact hv _ hz.1 hz.2

theorem off_cone (hδ : 0 < δ) (hδ' : δ < 1/8) {x : ℂ × ℂ} (hx : M.Char x)
    (hd : 1 - δ/2 ≤ 1 + M.r x.1) (hp : |x.2.re| ≤ 1 - δ) :
    √δ ≤ |x.2.im| := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hs
  apply (Real.sqrt_le_iff.mpr ⟨abs_nonneg _,?_⟩)
  rw [sq_abs]
  unfold Char at hx
  nlinarith [cartesian x.2]

theorem physical_half
    (hv : ∀ z : ℂ, z.re ∈ Ioo a b → |z.im| < W → 1 + M.r z = 1/cosh (l*z.im)^2)
    (hw : w < W) (hsmall : ∀ z, ‖fderiv ℝ M.r z‖ ≤ 1/100)
    (hcut : 1/2 ≤ c) (hgap : 1/cosh (l*w)^2 < c^2)
    (hs : ∀ z ∈ tsupport M.χ, z.re ∈ Ioo a b ∧ |z.im| < w)
    (hl : 0 < l) (hσ : |σ| = 1) {x : ℂ × ℂ} (hx : M.Char x)
    (hu : x.1.re ∈ Ioo a b) (hy : |x.1.im| < w)
    (hp : c ≤ σ * x.2.re) (he : x.1.re + σ*π/l ∈ Ioo a b) :
    ∃ s : ℝ, 0 < s ∧ M.frozen lee 1 0 s x =
      (conj x.1 + ((σ*π/l:ℝ):ℂ),conj x.2) ∧
      ∀ r ∈ Icc 0 s, |(M.frozen lee 1 0 r x).1.im| < w := by
  have hc := M.planar_chart hv
  have hs' := M.channel_of_chart hc norm_one hw hsmall hcut hgap
    (fun z hz => by simpa only [InStrip,horizontal,vertical] using hs z hz)
  have hc' : M.Chart 1 Complex.I a b w l :=
    M.planar_chart (fun z hz hz' => hv z hz (hz'.trans hw))
  obtain ⟨s,ht,hy',hf⟩ := M.physical_turn lee hs' hc' hl hσ hx
    (by simpa only [InStrip,horizontal,vertical] using And.intro hu hy)
    (by rwa [horizontal]) (by rwa [horizontal])
  simp only [Antipodal,InStrip,horizontal,vertical] at hy' hf
  refine ⟨s,ht,?_,fun r hr => (hf r hr).2⟩
  apply Prod.ext <;> apply Complex.ext <;> simp [hy'.1,hy'.2.1,hy'.2.2.1,hy'.2.2.2]


#print axioms horizontal
#print axioms vertical
#print axioms cartesian
#print axioms planar_chart
#print axioms off_cone
#print axioms physical_half
end Model
end Helmholtz.Instability.P1Flow

