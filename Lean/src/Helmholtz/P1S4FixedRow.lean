import Helmholtz.P1S4Canonical

/-! Lemma 4.4, C. Use the physical left Fourier prescription
to determine the row and its corresponding bounded operator.
Both are the same cutoffs as in the propagation statement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Embed
open scoped Real ContDiff Classical
namespace Helmholtz.P1S4Actual

def Pairs (b : Symbol) (h : ℝ) (u : Plane → State) : Prop :=
  ∀ p f, inner ℂ (u p) f = series (lift b) h f p

def fixedRow (b : Symbol) (h : ℝ) : Plane → State :=
  if H : ∃ u, Pairs b h u then H.choose else 0

def fixedOp (b : Symbol) (h : ℝ) : Op :=
  if H : ∃ B, Realization B (fixedRow b h) then H.choose else 0

variable {b : Symbol} {h A R : ℝ}

theorem Pairs.unique {u v : Plane → State} (hu : Pairs b h u) (hv : Pairs b h v) :
    u = v := by
  funext p
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [inner_sub_left,hu,hv,sub_self]

theorem fixed_row (hb : Budget (lift b) A R) (hh : 0 < h) :
    fixedRow b h = packet hb hh := by
  have ht : Pairs b h (packet hb hh) := P1S4Embed.represent hb hh
  have H : ∃ u, Pairs b h u := ⟨_,ht⟩
  rw [fixedRow,dif_pos H]
  exact H.choose_spec.unique ht

theorem Pure.pairs (hb : Pure b) (hh : 0 < h) : Pairs b h (fixedRow b h) := by
  obtain ⟨_,_,ht⟩ := budget hb.smooth hb.compact
  rw [fixed_row ht hh]
  exact P1S4Embed.represent ht hh

theorem Pure.realizes (hb : Pure b) (hh : 0 < h) :
    Realization (fixedOp b h) (fixedRow b h) := by
  obtain ⟨_,_,ht⟩ := budget hb.smooth hb.compact
  have H : ∃ B, Realization B (fixedRow b h) := by
    rw [fixed_row ht hh]
    exact cut_exists ht hh hb.compact
  rw [fixedOp,dif_pos H]
  exact H.choose_spec

theorem Pure.compact_row (hb : Pure b) (hh : 0 < h) : HasCompactSupport (fixedRow b h) := by
  obtain ⟨_,_,ht⟩ := budget hb.smooth hb.compact
  rw [fixed_row ht hh]
  exact packet_compact ht hh hb.compact

theorem Pure.cutoff (hb : Pure b) : Cutoff (fun _ => lift b) (fixedOp b) := by
  obtain ⟨_,_,ht⟩ := budget hb.smooth hb.compact
  have hk : HasCompactSupport (lift b) := by
    change HasCompactSupport (Complex.ofRealCLM ∘ Function.uncurry b)
    exact hb.compact.comp_left rfl
  refine ⟨⟨_,hk.isCompact.image continuous_fst,Eventually.of_forall fun _ =>
      ⟨ht.smooth,fun p hp => ⟨p,hp,rfl⟩⟩⟩,?_,Or.inl
    ⟨⟨_,hk.isCompact.image continuous_snd,Eventually.of_forall fun _ p hp => ⟨p,hp,rfl⟩⟩,?_⟩⟩
  · intro j
    obtain ⟨C,hC,hc⟩ := P1S4Short.bounded_cutoff (hk.iteratedFDeriv (𝕜:=ℝ) j)
      ((contDiff_infty.mp ht.smooth j).continuous_iteratedFDeriv le_rfl)
    exact ⟨C,hC,Eventually.of_forall fun _ => hc⟩
  filter_upwards [self_mem_nhdsWithin] with h hh f
  filter_upwards [(hb.realizes hh).acts f] with p hp
  exact ⟨ht.integrable hh f p,hp.trans (hb.pairs hh p f)⟩

#print axioms Pairs.unique
#print axioms fixed_row
#print axioms Pure.pairs
#print axioms Pure.realizes
#print axioms Pure.compact_row
#print axioms Pure.cutoff
end Helmholtz.P1S4Actual
end
