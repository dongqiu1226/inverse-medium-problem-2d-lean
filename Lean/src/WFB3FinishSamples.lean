import FinishB2Travel
import WFB3FinishAnnulus
import WFB3ArcMeasure
import CloseRegular

/-! main.tex, Lemmas 5.8–5.9. For 5.8 no lower bound on δ and no
dyadic restriction on K are used. Both the pointwise data and the
real supremum are taken on the full prescribed interval. For 5.9
the excluded set is measurable in arclength coordinates. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD Helmholtz.P1S5Flow
open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Concentration.Virial (allLaunches escapes)
open Helmholtz.Concentration.P1S5Geometry (arcSquare arcDistance lemma_5_9_measurable)
open Helmholtz.Concentration.BTwo.Ge.BVP (PathOmega smooth_contraction SmoothInitialValue
  affine_from_analysis)
open Helmholtz2D.Radius (radius)
set_option maxHeartbeats 2700000

variable {F : Forward} {H : Radial.Profile} {s β ε k₀ K₀ B : ℝ} {l : ℕ}

/-- The closure clause concerns the entire two-sign family, including
angular orders not selected by a given tolerance. -/
theorem lemma_5_8_physical (c : ClassicalFacts H) (hp : AxisPlancherel)
    (hf : Acoustic.ForwardProblem differentiableMedia F)
    (hk₀ : 0 < k₀) (hk : k₀ < K₀) (l : ℕ) (hs : 2 ≤ s)
    (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧
      (∀ n, UniformLimit s b n → allLaunches n ∧ escapes n) ∧
      ∀ K ≥ K₀, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (N : ℕ) (u v : Medium), 1 ≤ N ∧ u.n = samples N b s false ∧
        v.n = samples N b s true ∧ AnnularPrior l β ε s u ∧ AnnularPrior l β ε s v ∧
        onSet F (Icc k₀ K) δ u v ∧ maximum (mismatch F u v) (Icc k₀ K) ≤ δ ∧
        d*(radius K δ)^(-s) ≤ energyError u v := by
  obtain ⟨W,hW,labels⟩ := realizes_raw hf
  obtain ⟨b,d,hb',hd,hr,h⟩ := Direct.Acoustic.physical_tail hp c.relations c.nicholson
    c.hankel (Direct.Acoustic.physical_source c) hk₀ hk l hs hb hv he
  refine ⟨b,d,hb',hd,fun _ hn => escape_on_closure hp hs hb hv he hr hn,?_⟩
  intro K hK δ hδ hδ'
  obtain ⟨N,hN,hg,hgap,ht⟩ := h K hK δ hδ hδ'
  obtain ⟨u,hu,pu⟩ := annular_medium (hg false).1 (hg false).2
  obtain ⟨v,hv',pv⟩ := annular_medium (hg true).1 (hg true).2
  have ad : u ∈ differentiableMedia := by
    change ContDiff ℝ 1 u.n
    simpa only [Nat.cast_one] using contDiff_infty.mp pu.1 1
  have bd : v ∈ differentiableMedia := by
    change ContDiff ℝ 1 v.n
    simpa only [Nat.cast_one] using contDiff_infty.mp pv.1 1
  have point : onSet F (Icc k₀ K) δ u v := by
    intro t hmem
    rw [labels.error ad bd (hk₀.trans_le hmem.1),hu,hv']
    exact (ht W hW).1 t hmem
  refine ⟨N,u,v,hN,hu,hv',pu,pv,point,?_,?_⟩
  · refine csSup_le ((nonempty_Icc.mpr (hk.le.trans hK)).image _) ?_
    rintro _ ⟨t,hm,rfl⟩
    exact point t hm
  rw [annular_energy,hu,hv']
  exact hgap

theorem lemma_5_9_physical (ho : PathOmega) (hv' : SmoothInitialValue)
    (hB : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    let m := (l:ℝ)+β
    ∀ M : ℝ, 0 < M → ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧
      ∀ h ∈ Ioo 0 h₀, ∃ u ∈ smallClass l β ε, ∃ v ∈ smallClass l β ε,
        max (twoSize u) (twoSize v) ≤ C*h^(m-2) ∧
        c*h^m ≤ uniformError u v ∧ c*h^(m+1/2) ≤ energyError u v ∧
        ∃ E ⊆ arcSquare B, MeasurableSet E ∧ volume E ≤ ENNReal.ofReal (C*h^2) ∧
          ∀ q ∈ arcSquare B, q ∉ E → |arcDistance B u q - arcDistance B v q| ≤ C*h^M :=
  lemma_5_9_measurable (affine_from_analysis ho smooth_contraction hv') hB hm hb hv he

#print axioms lemma_5_8_physical
#print axioms lemma_5_9_physical
end Helmholtz.Main
end
