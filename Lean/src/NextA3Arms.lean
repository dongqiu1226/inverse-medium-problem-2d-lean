import NextA3All
import NextA1Finite
import HourAArms

/-! The two exterior legs are already physical row kernels. The middle
one uses the adjoint kernel and the causal time transform. No replacement
of an incoming disk symbol by an annular cutoff is made here. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory Causal
open scoped Real Topology ComplexConjugate
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.HourD (Operators)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.P1S4Budget (first divided)
open Helmholtz.ShortSymbol (Symbol)

variable {a b h T A C S ε : ℝ} {χ ϑ ω : ℝ → ℝ} {m n : ℝ → Plane → ℝ}
    {v w : Plane → ℝ} {u : Shape} {F : FilterChoice (turn*ε)}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {D : Operators} {B E J K L : Symbol}
    {rev : Bool} {s t : ResolvingRows} {M : Signal →L[ℂ] BandData a b}

def disk : Set Plane := Metric.closedBall 0 2

def Legs (m n : ℝ → Plane → ℝ) (u : Shape) (ε T : ℝ) (χ ϑ : ℝ → ℝ)
    (B E J K L : Symbol) (h A : ℝ) : Prop :=
  ∀ q v : Signal, ‖q‖ ≤ A → realTest v →
    ThreeBounds T h A (qNorm v)
      (fun t x y => conj (fieldKernel m E B χ h (-t) y x))
      (fun t x y => conj (fieldKernel m J K ϑ h t y x))
      (fun t x y => conj (fieldKernel n L B χ h (-t) y x))
      (first m u.θ u.β ε h q) (divided m n u.θ u.β ε h v)

theorem assemble_arm (hm : m h = smoothAt μ v h) (hn : n h = smoothAt μ w h)
    (hM : measuresRows χ (orderRows rev s t) M)
    (hs : ∀ x ∉ disk, ∀ E, s E x = 0)
    (hω : Clock ω T) (hu : ∀ t ∈ times T, |ω t| ≤ A)
    (h₁ : DiskDensity a b h A χ ω disk s (D.r (m h)) (m h) (fieldKernel m B E χ h))
    (h₂ : DiskDensity a b h A χ ω disk t (D.r (n h)) (n h) (fieldKernel n B L χ h))
    (hw : SourceWindow D μ F v a b h C ω (fieldKernel m J K ϑ h))
    (H : Legs m n u ε T χ ϑ B E J K L h A) :
    Nonempty (Arm D μ u F rev v w T h A C disk χ M) := by
  obtain ⟨W,hG,hW,he⟩ := hw
  have hc : Comparison rev T h A disk χ ω s t (D.r (m h)) (D.r (n h)) (m h) (n h)
      (fieldKernel m B E χ h) (adjKernel (fieldKernel m J K ϑ h))
      (fieldKernel n B L χ h) W M := by
    refine ⟨hM,hs,hω.smooth.continuous,clock_support hω,hu,h₁,h₂,?_⟩
    intro r _ z y hz hy
    have inv (X : Kernel) : adjKernel (adjKernel X) = X := by
      funext t x y
      simp [adjKernel]
    rw [inv]
    exact he r y z hy hz
  rw [hm,hn] at hc
  refine ⟨⟨s,t,_,_,_,W,ω,hc,hW,hG,?_⟩⟩
  intro q y hq hy
  have hq' : first m u.θ u.β ε h q = first (smoothAt μ v) u.θ u.β ε h q := by
    funext x
    rw [first,first,hm]
  have hy' : divided m n u.θ u.β ε h y =
      divided (smoothAt μ v) (smoothAt μ w) u.θ u.β ε h y := by
    funext x
    simp only [divided,Helmholtz.P1S4Budget.factor,hm,hn]
  rw [← hq',← hy']
  simpa only [reverse_kernel,adjKernel] using! H q y hq hy

def Direction (D : Operators) (μ : Measure Plane) (F : FilterChoice (turn*ε)) (u : Shape)
    (rev : Bool) (m n : ℝ → Plane → ℝ) (v w : Plane → ℝ) (B : Symbol)
    (S a b T h A C : ℝ) (χ : ℝ → ℝ) : Prop :=
  ∀ (p : Weights (m h)) (q : Weights (n h)) (M : Signal →L[ℂ] BandData a b),
    measuresRows χ (orderRows rev (observed p h (D.V (m h)) S B)
      (observed q h (D.V (n h)) S B)) M →
    Nonempty (Arm D μ u F rev v w T h A C disk χ M)

theorem direction (X : Early.Leg D m χ ω E S a b T) (Y : Early.Leg D n χ ω L S a b T)
    (H : Clock ω T) (hB : Causal.Fits S B) (hρ : ∀ x ∈ footprint B, ‖x‖ ≤ 13/8)
    {v w : ℝ → Plane → ℝ} (hm : ∀ h, m h = smoothAt μ (v h) h)
    (hn : ∀ h, n h = smoothAt μ (w h) h)
    (hL : ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A ≥ P, Legs m n u ε T χ ϑ B E J K L h A)
    (hw : ∀ᶠ h in 𝓝[>] (0:ℝ), SourceWindow D μ F (v h) a b h C ω (fieldKernel m J K ϑ h))
    (rev : Bool) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ A ≥ P,
      Direction D μ F u rev m n (v h) (w h) B S a b T h A C χ := by
  obtain ⟨P,hP,hp⟩ := hL
  obtain ⟨R,hR,hr⟩ := X.density B hB
  obtain ⟨U,hU,hu⟩ := Y.density B hB
  obtain ⟨V,hV,hv⟩ := clock_bound H
  refine ⟨P+R+U+V,by positivity,?_⟩
  filter_upwards [hp,hr,hu,hw,self_mem_nhdsWithin] with h hl hr hu hw hh A ha p q M hM
  have hh' : 0 < h := hh
  refine assemble_arm (hm h) (hn h) hM ?_ H (fun t ht => (hv t ht).trans (by linarith))
    ?_ ?_ hw (hl A (by linarith))
  · intro x hx r
    apply trace_zero hB.1 hh' p
    intro hx'
    exact hx (by simpa [disk,Metric.mem_closedBall] using
      (show ‖x‖ ≤ 2 by linarith [hρ x hx']))
  · intro r hs x hx y hy
    exact (hr p disk r hs x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro r hs x hx y hy
    exact (hu q disk r hs x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Helmholtz.Nontrapping.ShellGain.Late
end
