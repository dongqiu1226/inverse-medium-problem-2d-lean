import NextA1Screen

/-! The compact and the Fourier-tail alternatives at one physical box.
The latter uses the actual broken-flight test, without a limiting flow. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.P1Path Helmholtz.P1S4Actual Helmholtz.P1S4Moving
open Helmholtz.P1S4Reference Helmholtz.P1S4RawProp Helmholtz.P1S4Mask
open Helmholtz.P1S4Mass Helmholtz.P1S4Frequency Helmholtz.P1S4Integral
open Helmholtz.P1S4Triple
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding (Fn)
open scoped Real

private theorem frequency_bound {L N q v : Field} {K : Kernel} {U G Q V S : ℝ}
    (hu : 0 ≤ U) (hg : 0 ≤ G) (hq : Mass q S U G Q) (hv : Mass v S U G V)
    (hk : KernelBounds L N K U) {w : Ends} {h ρ : ℝ}
    (p : Spectra L N K U h ρ w)
    (hs : 
      (∀ ξ η, box h ρ (w 1).2 ξ → box h ρ (w 2).2 η → S ≤ ‖ξ-η‖) ∨
      (∀ ξ η, box h ρ (w 3).2 ξ → box h ρ (w 5).2 η → S ≤ ‖ξ+η‖)) :
    ‖term L N K q v‖ ≤ U^4 * G * Q * V := by
  have H {f g : Field} {A B : ℝ} (hf : Mass f S U G A) (hg' : Mass g S U G B) :
      U*((∫ x, ‖f x‖)*(U*(U*∫ ξ in P1Tail.exterior S, ‖𝓕 g ξ‖))) ≤ U^4 * G * A * B := by
    have hi : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
    have hj : 0 ≤ ∫ ξ in P1Tail.exterior S, ‖𝓕 g ξ‖ := integral_nonneg fun _ => norm_nonneg _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hf.physical
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg'.tail hu) hu)
      (by positivity) (hi.trans hf.physical)) hu).trans_eq ?_
    ring
  rcases hs with hsep|hsep
  · rw [p.left]
    refine (separated_difference hq.space hq.spectrum hv.space p.ia p.ib p.middleZ
      hu hu p.ampA hk.right p.ampB (S:=S) ?_).trans ((H hv hq).trans_eq (by ring))
    exact fun y ξ η hξ hη => hsep ξ η (p.first ξ hξ) (p.second y η hη)
  · refine (separated_sum hq.space hv.space hv.spectrum p.ic p.id p.right p.middleY
      hu hu hu hu p.ampC hk.left p.ampD hk.right hk.middle
      hk.measL hk.measN hk.measK (S:=S) ?_).trans (H hq hv)
    intro z ξ η hξ hη
    rw [add_comm]
    exact hsep η ξ (p.third z η hη) (p.fourth ξ hξ)

variable {m n : ℝ → Plane → ℝ} {w : Fn} {Z : Set Phase}
    {r T h ε U G Q V : ℝ} {q v : Field} {hr : 0 < r} {K : Triplet m n Z r}

set_option maxHeartbeats 800000 in
theorem Triplet.Screen.estimate (D : K.Screen hr T h U G) (H : ChainReady w Z T r)
    (hm : C1Close (m h) w r) (hn : C1Close (n h) w r)
    (hdm : ContDiff ℝ 1 (m h)) (hdn : ContDiff ℝ 1 (n h))
    (hh : 0 < h) (he : 0 < ε) (hε : 8*π*ε < r) (hg : 0 ≤ G)
    (x : Plane) (t : Times) (ht : ∀ i, |t i| ≤ T) (ht₁ : 0 ≤ t 1)
    (hq : Mass q ((2*ε+ε)/h) (U^5) (U^4*G) Q)
    (hv : Mass v ((2*ε+ε)/h) (U^5) (U^4*G) V) :
    ‖K.value hr h x t 1 q v‖ ≤ (U^5)^5*(U^4*G)*Q*V := by
  have hu := D.scale
  have hu' := zero_le_one.trans hu
  have hu₅ : 1 ≤ U^5 := one_le_pow₀ hu
  have hg' : 0 ≤ U^4*G := by positivity
  have hl := D.left _ (show |-(t 0)| ≤ T by rw [abs_neg]; exact ht 0)
  have hj := D.center _ (ht 1)
  have hn' := D.right _ (show |-(t 2)| ≤ T by rw [abs_neg]; exact ht 2)
  have hk := kernel_bounds hu K.region_compact D.volume D.a.filtered D.b.filtered
    D.c.filtered D.e.filtered (hl.row x) (hn'.row x) hj.raw
  have hf := spectra (w:=K.ends) hu K.region_compact D.volume D.a.filtered D.b.filtered
    D.c.filtered D.e.filtered (hl.row x) (hn'.row x) hj.raw D.a.support D.b.support
    D.e.support D.c.support
  let L := input (mask (screen hr K.first.stop) h) (side K.first.W h (-(t 0)) x)
  let N := input (mask (screen hr K.third.stop) h) (side K.third.W h (-(t 2)) x)
  let J := middle (mask (screen hr K.second.start) h) (mask (screen hr K.second.stop) h)
    (hub K.second.W h (t 1))
  rw [Triplet.value,norm_mul,norm_one]
  refine (mul_le_mul hu₅ (show ‖Helmholtz.P1S4Integral.term L N J q v‖ ≤ (U^5)^4*(U^4*G)*Q*V from ?_)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)
  by_cases hc : ∀ a ∈ (univ : Set Plane), ∀ y ∈ (univ : Set Plane),
      ‖L a‖ ≤ U^4*G ∨ ‖J a y‖ ≤ U^4*G ∨ ‖N y‖ ≤ U^4*G
  · exact P1S4Box.compact hg' hq hv hk (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hc
  push Not at hc
  obtain ⟨a,_,y,_,hl',hj',hn''⟩ := hc
  obtain ⟨h₁,hx⟩ := hl.outer D.a K.region_compact hu D.volume hg x a hl'
  obtain ⟨h₂,h₃,hz⟩ := hj.center D.b D.e K.region_compact hu D.volume hg a y hj'
  obtain ⟨h₅,hy⟩ := hn'.outer D.c K.region_compact hu D.volume hg x y hn''
  rw [dist_comm] at h₂ h₅
  have hmis := K.mismatch H hm hn hdm hdn t ht ht₁ hx hz hy
    ((dist_triangle _ a _).trans (by linarith only [h₁,h₂]))
    ((dist_triangle _ y _).trans (by linarith only [h₃,h₅]))
  have hs : 2*(2*r)+2*π*(2*ε+ε) ≤ 5*r := by
    linarith only [hε,show 0 ≤ π*ε by positivity]
  apply frequency_bound (by positivity) hg' hq hv hk hf
  rcases hmis with h₁₂|h₃₅
  · exact .inl (fun _ _ hx hy => Helmholtz.P1S4Frequency.separation hh hs hx hy h₁₂)
  exact .inr (fun _ _ hx hy => Helmholtz.P1S4Frequency.opposition hh hs hx hy h₃₅)

end Helmholtz.Nontrapping.ShellGain.Early
end
