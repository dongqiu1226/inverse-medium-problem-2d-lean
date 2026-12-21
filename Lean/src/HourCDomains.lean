import HourCOrderBase

/-!
Work on the actual weak domain at each point of the frequency
window. The auxiliary algebraic extension of P will never be used
on a vector outside its weak domain. The distributional sources are
also controlled uniformly in the same polynomial scale.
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

def Graph (M : Model ℂ) (s : ℝ) :=
  Weak insertTest (freeDifferential s) (baseOp area coordinates M)

def Domain (M : Model ℂ) (l : ℕ) (v : Window J → X) :=
  ∃ g : Window J → X, Estimate l 0 g ∧ ∀ w, Graph M w.k⁻¹ (v w) (g w)

theorem Domain.graph (hv : Domain M l v) (w : Window J) :
    Graph M w.k⁻¹ (v w) (action M w.k⁻¹ (v w)) := by
  obtain ⟨g,_,hg⟩ := hv
  rw [action_spec M _ _ _ (hg w)]
  exact hg w

theorem Domain.bound (hv : Domain M l v) :
    Estimate l 0 (fun w => action M w.k⁻¹ (v w)) := by
  obtain ⟨g,h,hg⟩ := hv
  exact h.congr ⟨0,fun w _ => (action_spec M _ _ _ (hg w)).symm⟩

theorem Domain.weaken (hv : Domain M l v) (he : l ≤ m) : Domain M m v := by
  obtain ⟨g,h,hg⟩ := hv
  exact ⟨g,h.weaken he,hg⟩

theorem domain_zero (M : Model ℂ) (l : ℕ) : Domain M l (fun _ : Window J => 0) := by
  refine ⟨fun _ => 0,⟨0,le_rfl,0,by simp⟩,?_⟩
  intro w i
  simp

theorem Domain.add (hu : Domain M l u) (hv : Domain M l v) :
    Domain M l (fun w => u w + v w) := by
  obtain ⟨g,h,hg⟩ := hu
  obtain ⟨q,k,hq⟩ := hv
  refine ⟨_,h.add k,?_⟩
  intro w i
  rw [inner_add_right,inner_add_right,hg w i,hq w i]

theorem Domain.sub (hu : Domain M l u) (hv : Domain M l v) :
    Domain M l (fun w => u w - v w) := by
  obtain ⟨g,h,hg⟩ := hu
  obtain ⟨q,k,hq⟩ := hv
  refine ⟨_,h.add k.neg,?_⟩
  intro w i
  rw [inner_sub_right,inner_add_right,inner_neg_right,hg w i,hq w i,sub_eq_add_neg]

/-- [Z] Differentiating a smooth compactly supported symbol twice
in the semiclassical scale preserves its uniform L² bound. -/
def CutRegular (A : Op ℂ LocalOp) : Prop :=
  ∀ M : Model ℂ, M.Background → ∀ a : Slice ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ v : X, ∃ g : X, Graph M s (realOp A s a v) g ∧ ‖g‖ ≤ C*‖v‖

theorem cut_domain (reg : CutRegular A) (bg : M.Background) {a : Slice ℂ}
    (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hv : Estimate l 0 v) :
    Domain M l (fun w => realOp A w.k⁻¹ a (v w)) := by
  obtain ⟨C,hC,h⟩ := reg M bg a hs hc
  choose g hg hnorm using fun w : Window J =>
    h w.k⁻¹ (inv_pos.mpr w.kpos) (inv_le_one_of_one_le₀ (window_k w)) (v w)
  obtain ⟨D,hD,hd⟩ := hv
  refine ⟨g,⟨C*D,by positivity,hd.mono ?_⟩,hg⟩
  intro w hw
  rw [mul_assoc]
  exact (hnorm w).trans (mul_le_mul_of_nonneg_left hw hC)

theorem graph_total (data : BackgroundData M F B) (w : Window J) :
    Graph M w.k⁻¹ (total M (F w.k) w.k⁻¹ w.aux.2) 0 :=
  total_weak M data.bg data.support (inv_pos.mpr w.kpos)
    (inv_le_one_of_one_le₀ (window_k w)) (data.gps _ (window_k w))
    data.normal data.fundamental (data.represents _ (window_k w)) _

theorem domain_initial (data : BackgroundData M F B) (reg : CutRegular A)
    {q : Bool → Slice ℂ} (hs : ∀ rev, ContDiff ℝ ∞ (q rev)) (hc : ∀ rev, HasCompactSupport (q rev)) :
    Domain M J (diskChannel M F A q (physicalP (J := J) M)).u := by
  have htot : Domain M J (fun w : Window J => total M (F w.k) w.k⁻¹ w.aux.2) :=
    ⟨fun _ => 0,⟨0,le_rfl,0,by simp⟩,graph_total data⟩
  have hcut (rev : Bool) :=
    cut_domain reg data.bg (hs rev) (hc rev) (total_size (J := J) data)
  exact htot.sub ((hcut false).add (hcut true))

theorem domain_inverse (data : BackgroundData M F B) (hv : Estimate l 0 v) :
    Domain M (l+J) (fun w => R M (F w.k) (v w)) :=
  ⟨v,hv.weaken (Nat.le_add_right _ _),fun w => background_weak M data.bg data.support
    (inv_pos.mpr w.kpos) (inv_le_one_of_one_le₀ (window_k w))
    (data.gps _ (window_k w)) data.fundamental (data.represents _ (window_k w)) _⟩

def graphFlow (o : Optics F A lee B) (cut : UnitCutoff A) (inf : InfinityPrinciple A)
    (reg : CutRegular A) (d : Margin h δ)
    (b : LeftBounds A (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) J) :
    RealWindow.Flow (diskAlgebra (medium h)
      (patchClass (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) J))
      (diskChannel (medium h) F A (select δ) (physicalP (medium h))) where
  cost := J
  ge := le_rfl
  field l v := Prepared h δ A l v ∧ Domain (medium h) l v
  initial := ⟨prepared_initial o cut inf d,domain_initial (data_of_optics o h) reg
    (RigidStrip.select_smooth d.pos) (RigidStrip.select_compact δ)⟩
  weak _ _ _ hm hv := ⟨⟨hv.1.1.weaken hm,hv.1.2⟩,hv.2.weaken hm⟩
  zero l := ⟨⟨admissible_zero h δ o.loc l,fun _ => tail_zero _⟩,domain_zero _ l⟩
  add _ _ _ hu hv :=
    ⟨⟨hu.1.1.add hv.1.1 o.loc,fun t => (hu.1.2 t).add (hv.1.2 t)⟩,hu.2.add hv.2⟩
  propagate _ _ _ _ ht hv := by
    have data := data_of_optics o h
    have hT := generated_local data o.loc b.localize ht
    exact ⟨prepared_propagation o inf d b ht hv.1,domain_inverse data (hT.bound _ _ hv.1.1.1)⟩
  inverse := physical_inverse A (select δ) (data_of_optics o h)

#print axioms Domain.bound
#print axioms domain_initial
#print axioms graphFlow
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
