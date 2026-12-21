import NextA1Leg
import NextA1Energy
import NextA2Range

/-! The source resolvent in the middle of the low-frequency
correction needs a plateau throughout the **closed** energy band.
Its spectral cutoff therefore has to be larger than either of the
two outer profiles. Choose all three escape times before the cells. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open Set MeasureTheory Filter
open scoped Topology Real InnerProduct ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Nontrapping.ShellGain.Causal
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt compactEscape common_exit)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.ShortSymbol (Symbol)

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {χ ϑ : ℝ → ℝ} {a b S A d k₀ C : ℝ}

theorem choose_green (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : Energy χ a b) (H' : Energy ϑ a b)
    (he : ∀ E ∈ tsupport χ, ϑ E = 1) (speed : Terminal.FiniteSpeed)
    (hg : compactEscape U) (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C) :
    ∃ (T : ℝ) («ω» ρ : ℝ → ℝ) (δ : ℝ), Clock «ω» T ∧ Profile ρ ∧ 0 < δ ∧
      (∀ E ∈ Icc (a^2) (b^2), ∀ s, |s-E| < δ → ρ s = 1) ∧
      ∀ {m : ℝ → Plane → ℝ}, MediumAt G U m d →
      ∃ L : Symbol, Leg D m χ «ω» L S a b T ∧ Nonempty (Exit m ρ «ω» S T) := by
  have ha := sq_pos_of_pos H.pos
  have hb := sq_pos_of_pos (H.pos.trans_le H.order)
  have hab : a^2 ≤ b^2 := pow_le_pow_left₀ H.pos.le H.order _
  obtain ⟨ρ,hρ⟩ := Arc.range_cut (half_pos ha) (show a^2/2 ≤ b^2+1 by linarith)
  have hr : Profile ρ := ⟨hρ.smooth,hρ.compact,fun _ hy => hρ.pos _ hy⟩
  obtain ⟨_,c,e,hc,he',hE,_,_⟩ := energy_band hr
  have rules := StaticConstruction.symbol_rules ref.classical
  have law := Terminal.cosine_law P.spectral speed
  obtain ⟨t,ht,hu⟩ := common_exit hg P.radius ha hb
    (H.cover.trans Ioo_subset_Icc_self) H.profile rules law
  obtain ⟨s,hs',hv⟩ := common_exit hg P.radius ha hb
    (H'.cover.trans Ioo_subset_Icc_self) H'.profile rules law
  obtain ⟨r,hr',hw⟩ := common_exit hg P.radius (sq_pos_of_pos hc)
    (sq_pos_of_pos (hc.trans he')) (hE.cover.trans Ioo_subset_Icc_self) hr rules law
  obtain ⟨«ω»,hω,hd⟩ := choose_clock (add_pos (add_pos ht hs') hr')
  have h₁ : Ready U S (t+s+r+2) χ «ω» := by
    intro m M d he
    exact hu _ (by linarith) «ω» (fun u h hn => le_trans (by linarith) (hd u h hn))
      m M.flow d M.smooth M.unique he M.solves
  have h₂ : Ready U S (t+s+r+2) ϑ «ω» := by
    intro m M d he
    exact hv _ (by linarith) «ω» (fun u h hn => le_trans (by linarith) (hd u h hn))
      m M.flow d M.smooth M.unique he M.solves
  have h₃ : Ready U S (t+s+r+2) ρ «ω» := by
    intro m M d he
    exact hw _ (by linarith) «ω» (fun u h hn => le_trans (by linarith) (hd u h hn))
      m M.flow d M.smooth M.unique he M.solves
  refine ⟨t+s+r+2,«ω»,ρ,min (a^2/2) 1,hω,hr,by positivity,?_,?_⟩
  · intro E hE s hs
    obtain ⟨hl,hu⟩ := lt_min_iff.mp hs
    exact hρ.one s ⟨by linarith [hE.1,(abs_lt.mp hl).1],by linarith [hE.2,(abs_lt.mp hu).2]⟩
  intro m M
  obtain ⟨X,L,hL,hb,hd⟩ :=
    outer_broad ref P (H.band hω) (H'.band hω) he h₁ h₂ M hs grad hp
  exact ⟨L,⟨X,hL,hb,hd⟩,h₃ M.motion d (M.family.and (M.admitted.mono fun _ hx => hx.1))⟩

end Helmholtz.Nontrapping.ShellGain.Early
end
