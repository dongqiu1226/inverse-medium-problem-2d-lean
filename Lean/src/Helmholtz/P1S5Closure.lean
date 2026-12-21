import Helmholtz.P1S5Global
import Helmholtz.P1S5Multiplier

/-!
Class C. Lemma 5.5, source/main.tex 1665–1668.
Construct the compact parameter family from SimpleFamily, including
uniform strict positivity on the whole plane and the fourth order
bounds used by the half-order multiplier.
-/
noncomputable section
namespace Helmholtz.P1S5Prior
open Helmholtz.Data Helmholtz.Interfaces Set Filter Metric MeasureTheory
open scoped Topology
set_option maxHeartbeats 1500000

abbrev Param (S : Set Medium) := ↥(closure (family S))

variable {S : Set Medium}

def media (hs : SimpleFamily S) (a : Param S) : Medium :=
  Classical.choose (realize hs a.property)

theorem media_spec (hs : SimpleFamily S) (a : Param S) :
    (media hs a).n = value a.val ∧ SimpleDisc (media hs a) 1 ∧
      ContDiff ℝ 4 (media hs a).n ∧ jet (media hs a).n = (a.val : Plane → Jet) :=
  Classical.choose_spec (realize hs a.property)

theorem medium_eq {m n : Medium} (he : m.n = n.n) : m = n := by
  have h₂ : m.l2 = n.l2 := by
    apply Lp.ext
    filter_upwards [m.l2_ae,n.l2_ae] with x hx hy
    rw [hx,hy,he]
  have hinf : m.linf = n.linf := by
    apply Lp.ext
    filter_upwards [m.linf_ae,n.linf_ae] with x hx hy
    rw [hx,hy,he]
  cases m
  cases n
  simp only [Medium.mk.injEq]
  exact ⟨he,h₂,hinf⟩

theorem covers (hs : SimpleFamily S) : S ⊆ range (media hs) := by
  obtain ⟨_,_,hr⟩ := uniform_fourth hs
  intro n hn
  let g : Section := ⟨jet n.n,jet_continuous (hr _ hn).1⟩
  let a : Param S := ⟨g,subset_closure (show g ∈ family S from ⟨n,hn,rfl⟩)⟩
  refine ⟨a,medium_eq ?_⟩
  rw [(media_spec hs a).1]
  funext x
  rfl

theorem evaluation (hs : SimpleFamily S) :
    Continuous (fun p : Param S × Plane => (media hs p.1).n p.2) := by
  simp_rw [fun a => (media_spec hs a).1]
  have he : Continuous (fun p : Param S × Plane => p.1.val p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact (continuousMultilinearCurryFin0 ℝ Plane ℝ).continuous.comp
    ((continuous_apply (0 : Fin 5)).comp he)

theorem uniform_positive (hs : SimpleFamily S) (hne : S.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ a : Param S, ∀ x, c ≤ (media hs a).n x := by
  obtain ⟨n,hn⟩ := hne
  obtain ⟨a,_⟩ := covers hs hn
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  have hk := (isCompact_univ (X := Param S)).prod (isCompact_closedBall (0:Plane) 1)
  have hm : (a,(0:Plane)) ∈ (univ : Set (Param S)) ×ˢ closedBall 0 1 :=
    ⟨mem_univ _,mem_closedBall_self zero_le_one⟩
  obtain ⟨p,_,hmin⟩ := hk.exists_isMinOn ⟨_,hm⟩ (evaluation hs).continuousOn
  refine ⟨min 1 ((media hs p.1).n p.2),lt_min one_pos ((media hs p.1).pos p.2),
    min_le_left _ _,?_⟩
  intro b x
  rcases le_total ‖x‖ 1 with h|h
  · exact (min_le_right _ _).trans (hmin (show (b,x) ∈ _ from
      ⟨mem_univ _,by simpa using h⟩))
  rw [(media hs b).exterior _ h]
  exact min_le_left _ _

theorem regular_prior (hs : SimpleFamily S) (hne : S.Nonempty) :
    ∃ c U B : ℝ, 0 < c ∧ c < U ∧ 1 ≤ B ∧
      ∀ n ∈ S, Helmholtz.P1S5Symbol.Regular c U B n := by
  obtain ⟨c,hc,hc',h⟩ := uniform_positive hs hne
  obtain ⟨B,hB,hS⟩ := uniform_fourth hs
  refine ⟨c,B+1,B,hc,by linarith,hB,?_⟩
  intro n hn
  obtain ⟨a,rfl⟩ := covers hs hn
  obtain ⟨hd,hb,_⟩ := hS _ hn
  refine ⟨hd,?_,fun i _ hi => hb i hi⟩
  intro x
  have hh := hb 0 (by norm_num) x
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_pos ((media hs a).pos x)] at hh
  exact ⟨h a x,by linarith⟩

#print axioms media_spec
#print axioms medium_eq
#print axioms covers
#print axioms evaluation
#print axioms uniform_positive
#print axioms regular_prior
end Helmholtz.P1S5Prior
end
