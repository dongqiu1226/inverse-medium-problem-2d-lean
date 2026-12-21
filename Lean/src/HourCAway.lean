import HourCWeyl

/-!
The source left by subtracting the two real angular cutoffs is
invisible on every patch. The only wavefront input concerning a
commutator is the support rule for ordinary Weyl expansions. No
assertion about this particular cut, incoming field or patch family
is assumed.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open Helmholtz.Instability.Strip
open RigidStrip (medium Margin Optics select)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J r p l m : ℕ} {h : LensData r p} {δ c : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)} {A : Op ℂ LocalOp}
    {M : Model ℂ} {bg : M.Background} {hc : 0 < c}
    {T U : Operators J Directions X} {v u : Window J → X}

/-- [Z] The microlocal support of a Weyl commutator is contained
in the support of its complete formal expansion. The two symbols
here are the polynomial differential symbol and a compact symbol. -/
def WeylSupport (A : Op ℂ LocalOp) : Prop :=
  ∀ M : Model ℂ, M.Background → ∀ t : ℕ → ℝ, (∀ i, 0 < t i) →
    StrictAnti t → Tendsto t atTop (𝓝 0) →
    ∀ a : Slice ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
    ∀ v g f : ℕ → X, Moderate t v → Moderate t g → Moderate t f →
      (∀ i, Graph M (t i) (v i) (g i)) →
      (∀ i, Graph M (t i) (realOp A (t i) a (v i)) (f i)) →
      let y := fun i => f i - realOp A (t i) a (g i)
      Tail t y ∧ ∀ x : ℂ × ℂ, ‖x.1‖ < 4 → x ∈ WF A t y →
        x ∈ WF A t v ∧ ¬ Vanishing M a x

theorem select_vanishes (d : Margin h δ) (rev : Bool) {x : ℂ × ℂ}
    (hx : x.1 ∈ tsupport (medium h).χ) (he : (medium h).Char x) :
    Vanishing (medium h) (select δ rev) x := by
  have hp : ‖x.2‖ ≤ 1 := by
    unfold Model.Char at he
    nlinarith [((disk_margin h).1.range x.1).2]
  refine vanishing_of_flat (RigidStrip.gate_smooth δ rev) ?_
    (RigidStrip.select_axis δ rev (((disk_margin h).1.inside _ hx).1) hp)
  filter_upwards [(strip_open _ _ _ _ _).mem_nhds (d.chan.patches _ hx)] with y hy
  exact d.chan.flat y hy

def direct (M : Model ℂ) (F : ℝ → DiskOp) (w : Window J) : X :=
  total M (F w.k) w.k⁻¹ w.aux.2

def cutoffSource (M : Model ℂ) (F : ℝ → DiskOp) (A : Op ℂ LocalOp)
    (a : Slice ℂ) (w : Window J) : X :=
  action M w.k⁻¹ (realOp A w.k⁻¹ a (direct M F w))

theorem silent_source (o : Optics F A lee B) (d : Margin h δ)
    (reg : CutRegular A) (rule : WeylSupport A) (rev : Bool) (t : Track J) :
    let y := fun i => cutoffSource (medium h) F A (select δ rev) (t.pt i)
    Moderate t.h y ∧ Tail t.h y ∧
      ∀ x ∈ WF A t.h y, x.1 ∉ tsupport (medium h).χ := by
  intro y
  have data := data_of_optics o h
  have hs := RigidStrip.select_smooth d.pos rev
  have hc := RigidStrip.select_compact δ rev
  have ht := total_size (J := J) data
  have hp := cut_domain reg data.bg hs hc ht
  have hy : Moderate t.h y := t.moderate hp.bound
  have hz : Moderate t.h (fun _ => (0:X)) :=
    ⟨0,0,le_rfl,Eventually.of_forall fun i => by simp⟩
  have H := rule (medium h) data.bg t.h t.mesh.pos t.anti t.mesh.zero
    (select δ rev) hs hc _ _ y (t.moderate ht) hz hy
    (fun i => graph_total data (t.pt i)) (fun i => hp.graph (t.pt i))
  simp only [map_zero,sub_zero] at H
  refine ⟨hy,H.1,?_⟩
  intro x hx hd
  obtain ⟨hw,hv⟩ := H.2 x (by linarith [(data.bg.inside _ hd).1]) hx
  have he := plane_wf (medium h) lee data.bg data.support t.mesh.pos t.mesh.upper
    t.mesh.zero t.anti o.principle o.loc o.normal o.fundamental
    (F := fun i => F (t.pt i).k) (fun i => (o.free _ (window_k (t.pt i))).1)
    (fun i => (o.free _ (window_k (t.pt i))).2) (fun i => (t.pt i).aux.2) x hw hd
  exact hv (select_vanishes d rev hd he)

theorem rejects_source (o : Optics F A lee B) (d : Margin h δ)
    (reg : CutRegular A) (rule : WeylSupport A) (laws : LeftSymbols A)
    (rev : Bool) (hT : OrderZero (medium h) l T) :
    Rapid (fun w => T w (cutoffSource (medium h) F A (select δ rev) w)) := by
  apply rapid_of_tracks
  intro t
  obtain ⟨hm,ht,hx⟩ := silent_source o d reg rule rev t
  have hg := hT
  obtain ⟨_,g,_,hr,_⟩ := hg
  apply laws.negligible (disk_margin h).1 hT g hr t _ hm ht
  exact fun x hw hd => (hx x hw hd).elim

theorem physical_away (o : Optics F A lee B) (d : Margin h δ)
    (reg : CutRegular A) (rule : WeylSupport A) (laws : LeftSymbols A)
    {f : Window J → Symbols (medium h) (Real.sqrt δ)}
    (hf : Size (diskJets (medium h) (Real.sqrt δ)) l 0 f) :
    let E := diskChannel (medium h) F A (select δ) (physicalP (J := J) (medium h))
    Rapid (fun w => quantize (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) w (f w)
      (E.P w (E.u w))) := by
  intro E
  have hT := (laws.amplitude (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) hf).1
  have hq (rev : Bool) := rejects_source o d reg rule laws rev hT
  refine ((hq false).add (hq true)).neg.congr ⟨0,?_⟩
  intro w _
  have hz := action_spec (medium h) _ _ _ (graph_total (data_of_optics o h) w)
  simp only [E,diskChannel,offAxis,physicalP,projected,cutoffSource,direct,map_sub,map_add,
    hz,zero_sub,map_neg]

#print axioms select_vanishes
#print axioms silent_source
#print axioms physical_away
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
