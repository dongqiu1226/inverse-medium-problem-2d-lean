import HourDPoint
import HourDClassEscape
import HourComplement
import HourFTerminal

/-! Close the complementary cutoff estimate of §4.5 at a point,
and realize the terminal data used in both window estimates. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Direct.Cut (synthesisValue)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (smoothing_bounds compactEscape arrival ClassAt)
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Paper.SmoothRows (weighted)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.Interfaces (Smoothing LimitUniqueness Trajectory)
open Helmholtz.P1S4Exterior (SymbolRules)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Bounds)
open Helmholtz.Concentration.Virial (flatOutside)

variable {Y : Radial.Profile} {D : Operators} {G : Set (Plane → ℝ)}
  {m : ℝ → Plane → ℝ} {B : Symbol} {χ «ω» : ℝ → ℝ} {a b T d S C k₀ A : ℝ}

theorem point_gain (P : Physics Y G D S k₀ A d) (H : Band χ «ω» a b T)
    (X : Exit m χ «ω» S T) (hm : Smoothing m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hs : 4 ≤ S) (hb : Pure B) (hl : Localization m χ T S B)
    (grad : PoissonGradient C) (hp : 0 ≤ C) (n : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ w : Weights (m h), ∀ E ∈ Icc (a^2) (b^2), χ E = 1 →
      ∀ x : Plane, ‖x‖ ≤ 2 →
        ‖weighted (m h) (D.r (m h) (Real.sqrt E/h)) x -
          observed w h (D.V (m h)) S B E x‖ ≤ Z*h^n := by
  obtain ⟨M,hM,hbound⟩ := smoothing_bounds hm
  obtain ⟨_,F,_,hF,hw⟩ := weight_uniform hm
  obtain ⟨J,hJ,hcol⟩ := complement_gain P H X hm hg hs hb hl (2*n+4)
  obtain ⟨Z,hZ,hz⟩ := point_lift P.classical P.cuts P.bounded hs P.lower
    grad hp hb hM.le hF hJ b n
  have hsml : ∀ᶠ h in 𝓝[>] (0:ℝ), (max 1 k₀)*h < a :=
    (continuousAt_const.mul continuousAt_id).continuousWithinAt.eventually
      (gt_mem_nhds (show max 1 k₀*(0:ℝ) < a by simpa using H.pos))
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hg,hbound,hw,hcol,hsml,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with s hms ht hws hcols ha hh hu
  intro w E hE hχ
  have hp' : 0 < s := hh
  obtain ⟨hl',hu'⟩ := wave_range H.pos hp' H.order hE
  have hk := ((le_div_iff₀ hp').mpr ha.le).trans hl'
  exact hz _ hms.2 hms.1 ht.1 w (hws.2.2 w) s E hp' (le_of_lt hu)
    ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)
    (by rw [mul_comm]; exact (le_div_iff₀ hp').mp hu') (hcols w E hE hχ)

theorem exit_family {𝒢 : ClassAt} (hg : compactEscape 𝒢) (hc : 0 < C)
    (hs : 3/2 < S) (ha : 0 < a) (hb : 0 < b) (hχ : tsupport χ ⊆ Icc a b)
    (H : P1S4Profile.Profile χ) (rules : SymbolRules) (law : Terminal.CosineLaw) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ «ω» : ℝ → ℝ,
      (∀ t ∈ Ioc 0 T, deriv «ω» t ≠ 0 → T₀ ≤ t) →
      ∀ (m : ℝ → Plane → ℝ) (Ψ : ℝ → ℝ → Plane × Plane → Plane × Plane),
      Smoothing m → LimitUniqueness m →
      (∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ 𝒢 h ∧ Bounds (m h) C ∧ ContDiff ℝ 1 (m h) ∧
        flatOutside (m h) (3/2)) →
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ q, Trajectory (m h) q (fun t => Ψ h t q)) →
      Nonempty (Exit m χ «ω» S T) := by
  obtain ⟨T₀,h₀,h⟩ := arrival hg hc hs ha hb hχ
  refine ⟨T₀,h₀,?_⟩
  intro T hT «ω» hω m Ψ hm hu hg' hf
  obtain ⟨K,R,hR,hK,hout,h₁⟩ := h T hT
  obtain ⟨ψ,W,hp,he,hw,hr⟩ := Terminal.physical rules law hm hu hf H
    (by linarith : 0 < S) h₀.le (h₀.le.trans hT) hK (h₁ m Ψ hg' hf) hout
  exact ⟨⟨T₀,S+1,R,ψ,W,by linarith,hR,he,hp,hw,hω,hr⟩⟩

#print axioms point_gain
#print axioms exit_family
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
