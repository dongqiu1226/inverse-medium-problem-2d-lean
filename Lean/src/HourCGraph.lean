import HourCDisk
import WFC1Reciprocity

/-!
The operator P needed by the finite algebra acts on a full L² vector
space. Its distributional domain need not be closed or all of L².
An algebraic complement extends its unique weak action linearly.
No continuity of that extension is asserted or used.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

section Extension

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem graph_extension (g : V → V → Prop) (hz : g 0 0)
    (ha : ∀ x y u v, g x y → g u v → g (x+u) (y+v))
    (hc : ∀ (c : ℝ) x y, g x y → g (c • x) (c • y))
    (hu : ∀ x y z, g x y → g x z → y = z) :
    ∃ P : V →ₗ[ℝ] V, ∀ x y, g x y → P x = y := by
  let W : Submodule ℝ V := {
    carrier := {x | ∃ y, g x y}
    zero_mem' := ⟨0,hz⟩
    add_mem' := by
      rintro x u ⟨y,hy⟩ ⟨v,hv⟩
      exact ⟨_,ha _ _ _ _ hy hv⟩
    smul_mem' := by
      rintro c x ⟨y,hy⟩
      exact ⟨_,hc _ _ _ hy⟩ }
  obtain ⟨Z,hZ⟩ := Submodule.exists_isCompl W
  let r := fun x y : V => ∃ v ∈ Z, g (x-v) y
  have total (x : V) : ∃ y, r x y := by
    have he : x ∈ W ⊔ Z := by rw [hZ.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp he
    obtain ⟨y,hy⟩ := (show ∃ y, g u y from hu)
    exact ⟨y,v,hv,by rw [← he,add_sub_cancel_right]; exact hy⟩
  have unique (x y z : V) (hy : r x y) (hz : r x z) : y = z := by
    obtain ⟨v,hv,hy⟩ := hy
    obtain ⟨w,hw,hz⟩ := hz
    have hm : v - w ∈ W := by
      rw [show v-w = (x-w)-(x-v) by abel]
      exact W.sub_mem (show x-w ∈ W from ⟨_,hz⟩) (show x-v ∈ W from ⟨_,hy⟩)
    have he : v-w = 0 := Submodule.disjoint_def.mp hZ.disjoint _ hm (Z.sub_mem hv hw)
    rw [sub_eq_zero.mp he] at hy
    exact hu _ _ _ hy hz
  choose f hf using total
  let P : V →ₗ[ℝ] V := {
    toFun := f
    map_add' := by
      intro x u
      apply unique _ _ _ (hf _)
      obtain ⟨v,hv,hx⟩ := hf x
      obtain ⟨w,hw,hu⟩ := hf u
      exact ⟨v+w,Z.add_mem hv hw,by rw [show x+u-(v+w)=x-v+(u-w) by abel]; exact ha _ _ _ _ hx hu⟩
    map_smul' := by
      intro c x
      change f (c • x) = c • f x
      apply unique _ _ _ (hf _)
      obtain ⟨v,hv,hx⟩ := hf x
      exact ⟨c • v,Z.smul_mem _ hv,by rw [← smul_sub]; exact hc _ _ _ hx⟩ }
  exact ⟨P,fun x y h => unique _ _ _ (hf x) ⟨0,Z.zero_mem,by rwa [sub_zero]⟩⟩

end Extension

variable (M : Model ℂ)

def ActionAt (t : ℝ) (P : P1Off.Op X) :=
  ∀ x y : X, Weak insertTest (freeDifferential t) (baseOp area coordinates M) x y → P x = y

theorem exists_action (t : ℝ) : ∃ P, ActionAt M t P := by
  refine graph_extension (Weak insertTest (freeDifferential t) (baseOp area coordinates M)) ?_ ?_ ?_ ?_
  · intro i
    simp
  · intro x y u v h k i
    rw [inner_add_right,inner_add_right,h i,k i]
  · intro c x y h i
    rw [inner_smul_right_eq_smul,inner_smul_right_eq_smul,h i]
  · intro x y z hy hz
    exact test_eq test_dense (fun i => (hy i).symm.trans (hz i))

def action (t : ℝ) : P1Off.Op X := Classical.choose (exists_action M t)

theorem action_spec (t : ℝ) : ActionAt M t (action M t) :=
  Classical.choose_spec (exists_action M t)

def physicalP {J : ℕ} : Operators J Directions X := fun w => action M w.k⁻¹

variable {F : DiskOp} {B : ℂ → ℂ} {t : ℝ}

theorem source_inverse (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : GPSDirect t F)
    (hu : Fundamental B) (hf : Represents area F (radial coordinates t B)) (v : X) :
    action M t (R M F v) = v :=
  action_spec M t _ _ (background_weak M bg hb ht ht' hg hu hf v)

theorem compact_action (ht : 0 < t)
    (hu : Fundamental B) (hf : Represents area F (radial coordinates t B)) (f : CompactTest) :
    action M t (insertTest f) =
      differential insertTest (freeDifferential t) (baseOp area coordinates M) f := by
  apply action_spec
  intro i
  exact TestSpace.symmetry (disk_inverse hu ht (radial_integrable_full hu ht) hf)
    (self_base area coordinates M) i f

private theorem first_identity {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (G R M : Y →L[ℂ] Y) (hl : ∀ y, R y = G (y + M (R y)))
    (hu : ∀ y, y = G (M y) → y = 0) (y : Y) : R y = G y + R (M (G y)) := by
  apply sub_eq_zero.mp
  apply hu
  have he : ∀ z, R z - G z = G (M (R z)) := by
    intro z
    exact sub_eq_iff_eq_add.mpr ((hl z).trans (by rw [map_add,add_comm]))
  simp only [map_sub,map_add]
  have h₁ := he y
  have h₂ := he (M (G y))
  rw [← h₁,← h₂]
  abel

theorem compact_inverse (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : GPSDirect t F)
    (hu : Fundamental B) (hf : Represents area F (radial coordinates t B)) (f : CompactTest) :
    R M F (action M t (insertTest f)) = insertTest f := by
  obtain ⟨N,hn,h⟩ := M.profile_margin bg hb
  have hpos : 0 < N := by linarith
  obtain ⟨he,hz,_⟩ := physical_volume M N 0 hg ht ht'
    (h N le_rfl 0 (by rw [abs_zero]; positivity))
  simp only [physicalV,zero_smul,add_zero] at he hz
  have h₁ := first_identity F (R M F) (baseOp area coordinates M) he hz (freeDifferential t f)
  have h₂ := (disk_inverse hu ht (radial_integrable_full hu ht) hf f).1
  rw [compact_action M ht hu hf,differential,map_sub,h₁,h₂,add_sub_cancel_right]

#print axioms graph_extension
#print axioms source_inverse
#print axioms compact_inverse
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
