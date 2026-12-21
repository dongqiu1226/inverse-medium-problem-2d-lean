import HourAGram

/-!
Use common-flow estimates along a varying pair. The coefficients
are only identified at the sampled h. Thus this result also applies to
subsequences of distinct media approaching a common limit.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set Filter Topology MeasureTheory
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.P1S4Actual (near)
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.P1S4Reference (Approaches)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Budget (first divided)
open Helmholtz.WFA3 (CutPair)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.HourD (Operators)
open scoped Real

variable {a b h T A C R l ε : ℝ} {m n : ℝ → Plane → ℝ}
    {χ ϑ ω : ℝ → ℝ} {B Z : Set Phase} {L J N : CutPair B R l}
    {u : Shape} {F : FilterChoice (turn*ε)}

def BothUniform (u : Shape) (m n : ℝ → Plane → ℝ) (T ε : ℝ)
    (χ ϑ : ℝ → ℝ) (L J K N : CutPair B R l) :=
  Uniform u m n T ε χ ϑ L J N ∧ Uniform u n m T ε χ ϑ N K L

theorem two_directions (hc : Calculus) (a : Plane → ℝ) (ha : ContDiff ℝ 1 a)
    (T : ℝ) (hT : 0 ≤ T) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, z.2 ≠ 0) (M : Motion m) (N : Motion n)
    (hu : Approaches m a) (hv : Approaches n a)
    (u : Shape) (R l : ℝ) (hl : 0 < l) :
    ∃ r ε : ℝ, ∃ F : FilterChoice (turn*ε), u.Compatible (turn*ε) F ∧
      0 < r ∧ 0 < ε ∧ 8*π*ε < r ∧
      ∀ {χ ϑ : ℝ → ℝ}, Profile χ → Profile ϑ →
      ∀ (L J K N : CutPair B R l) (z : Phase), z ∈ Z →
      near L.incoming z r → near N.incoming z r →
      BothUniform u m n T ε χ ϑ L J K N := by
  obtain ⟨r,hr,H⟩ := uniform_static hc a ha T hT hz hb he M.smooth N.smooth M.unique
    N.unique hu hv M.solves N.solves u R l hl
  obtain ⟨s,hs,I⟩ := uniform_static hc a ha T hT hz hb he N.smooth M.smooth N.unique
    M.unique hv hu N.solves M.solves u R l hl
  let ε := min r s / (16*π)
  have he' : 0 < ε := by unfold ε; positivity
  have he'' : 8*π*ε < min r s := by
    rw [show 8*π*ε = min r s/2 by unfold ε; field_simp; ring]
    exact half_lt_self (by positivity)
  obtain ⟨F,hF⟩ := u.choose (mul_pos turn_pos he')
  refine ⟨min r s,ε,F,hF,by positivity,he',he'',?_⟩
  intro χ ϑ hχ hϑ L J K N z hZ hL hN
  exact ⟨H ε he' (he''.trans_le (min_le_left _ _)) hχ hϑ L J N z hZ
    (fun _ h => (hL _ h).trans (min_le_left _ _))
    (fun _ h => (hN _ h).trans (min_le_left _ _)),
    I ε he' (he''.trans_le (min_le_right _ _)) hχ hϑ N K L z hZ
    (fun _ h => (hN _ h).trans (min_le_right _ _))
    (fun _ h => (hL _ h).trans (min_le_right _ _))⟩

variable {μ : Measure Plane} [IsProbabilityMeasure μ] {D : Operators}
    {v w : Plane → ℝ} {s t : ResolvingRows} {rev : Bool}
    {Ω : Set Plane} {M : Signal →L[ℂ] BandData a b}

def SourceWindow (D : Operators) (μ : Measure Plane) (F : FilterChoice (turn*ε))
    (v : Plane → ℝ) (a b h C : ℝ) (ω : ℝ → ℝ) (V : Kernel) :=
  ∃ W : Kernel,
    GreenWindow (D.R (smoothAt μ v h)) (smoothAt μ v h) (F.defect μ h v) W a b h C ∧
    joint W ∧ ∀ E x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → W E x y = upperTime h ω V E x y

theorem Uniform.arm (H : Uniform u m n T ε χ ϑ L J N) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ A : ℝ, P ≤ A →
      ∀ {a b C : ℝ} {μ : Measure Plane} [IsProbabilityMeasure μ]
        {v w : Plane → ℝ} {D : Operators}
        {s t : ResolvingRows} {rev : Bool} {F : FilterChoice (turn*ε)}
        {Ω : Set Plane} {M : Signal →L[ℂ] BandData a b} {ω : ℝ → ℝ},
      m h = smoothAt μ v h → n h = smoothAt μ w h →
      measuresRows χ (orderRows rev s t) M →
      (∀ x ∉ Ω, ∀ E, s E x = 0) →
      Continuous ω → (∀ t ∉ times T, ω t = 0) → (∀ t ∈ times T, |ω t| ≤ A) →
      DiskDensity a b h A χ ω Ω s (D.r (m h)) (m h) (fieldKernel m L.incoming L.out χ h) →
      DiskDensity a b h A χ ω Ω t (D.r (n h)) (n h) (fieldKernel n N.incoming N.out χ h) →
      SourceWindow D μ F v a b h C ω (fieldKernel m J.out J.incoming ϑ h) →
      Nonempty (Arm D μ u F rev v w T h A C Ω χ M) := by
  obtain ⟨P,hP,hbound⟩ := H
  refine ⟨P,hP,?_⟩
  filter_upwards [hbound] with h hh
  intro A hA a b C μ inst v w D s t rev F Ω M ω hm hn hM hs hω hk hu h₁ h₂ hw
  obtain ⟨W,hG,hW,he⟩ := hw
  have hcomp := fixed_comparison L J N hM hs hω hk hu h₁ h₂ he
  rw [hm,hn] at hcomp
  refine ⟨⟨s,t,_,_,_,W,ω,hcomp,hW,hG,?_⟩⟩
  intro q y hq hy
  have hq' : first m u.θ u.β ε h q = first (smoothAt μ v) u.θ u.β ε h q := by
    funext x
    rw [first,first,hm]
  have hy' : divided m n u.θ u.β ε h y =
      divided (smoothAt μ v) (smoothAt μ w) u.θ u.β ε h y := by
    funext x
    simp only [divided,Helmholtz.P1S4Budget.factor,hm,hn]
  rw [← hq',← hy']
  exact hh A hA q y hq hy

end Helmholtz.Nontrapping.ShellGain.Causal
end
