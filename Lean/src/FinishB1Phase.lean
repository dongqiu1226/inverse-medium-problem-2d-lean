import FinishB1Integral

/-! Vary the C⁴ scalar coefficient and the initial state in one
implicit function argument. The field is C³ on the ambient Banach
space. The derivative in the phase path is inverted by the Volterra
series. Only a local branch is chosen. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric MeasureTheory
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleDisc)
open Helmholtz.Interfaces.RayForms (PhaseState field_c1 geodesicField)
open Helmholtz.Interfaces.RayForms.OpticalPath (Path Op Mat liftPhase unitEquiv)
open Helmholtz.WFB2.Paths (integrate multiply act_estimate volterra_unit)
open Helmholtz.WFB1.Paths (compose_regular eval_derivative)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
set_option backward.isDefEq.respectTransparency false

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

def join : A × C(I,B) →L[ℝ] C(I,A × B) := by
  let L : A × C(I,B) →ₗ[ℝ] C(I,A × B) :=
    { toFun := fun p => ⟨fun t => (p.1,p.2 t),continuous_const.prodMk p.2.continuous⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply L.mkContinuous 1
  intro p
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖(p.1,p.2 t)‖ ≤ ‖p‖
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max le_rfl (p.2.norm_coe_le_norm _)

abbrev Initial := Model × PhaseState

namespace Floor
variable (b : Floor) {u : Model} {n : Medium} {R : ℝ}

def vector (b : Floor) : C(Initial,PhaseState) := ⟨b.field,b.field_smooth.continuous⟩

def equation (z : Initial × Path) : Path :=
  z.2 - integrate (b.vector.comp (join (z.1.1,z.2))) - liftPhase z.1.2

theorem equation_smooth : ContDiff ℝ 3 b.equation := by
  have h : ContDiff ℝ 3 (b.vector.comp : C(I,Initial) → Path) := by
    simpa using! compose_regular (E:=Initial) (F:=PhaseState) 3 b.vector
      (by simpa using! b.field_smooth)
  have hj : ContDiff ℝ 3 (join (A:=Model) (B:=PhaseState) : Model × Path → C(I,Initial)) :=
    (join (A:=Model) (B:=PhaseState)).contDiff
  exact (contDiff_snd.sub ((integrate : Op).contDiff.comp
    (h.comp (hj.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))))).sub
    (liftPhase.contDiff.comp (contDiff_snd.comp contDiff_fst))

theorem equation_eq (h : b.agrees u n) (hd : SimpleDisc n R) (p : PhaseState) (w : Path) :
    b.equation ((u,p),w) = w - integrate ((fieldPath n hd.2.1).comp w) - liftPhase p := by
  have he : b.vector.comp (join (u,w)) = (fieldPath n hd.2.1).comp w := by
    ext1 t
    exact b.field_actual h _
  rw [equation]
  exact congrArg (fun F : Path => w - integrate F - liftPhase p) he

theorem equation_regular (h : b.agrees u n) (hd : SimpleDisc n R) (p : PhaseState) (w : Path) :
    (fderiv ℝ b.equation ((u,p),w) ∘L ContinuousLinearMap.inr ℝ Initial Path).IsInvertible := by
  let D : C(PhaseState,Mat) :=
    ⟨fderiv ℝ (geodesicField n),(field_c1 hd.2.1).continuous_fderiv one_ne_zero⟩
  have hf : HasFDerivAt ((fieldPath n hd.2.1).comp : Path → Path)
      (multiply (D.comp w)) w := by
    refine eval_derivative (L:=fun v : Path => multiply (D.comp v))
      ((multiply (E:=PhaseState)).continuous.comp D.continuous_postcomp).continuousAt ?_
    intro t v
    exact (((field_c1 hd.2.1).differentiable one_ne_zero) (v t)).hasFDerivAt.comp v
      (ContinuousMap.evalCLM ℝ t : Path →L[ℝ] PhaseState).hasFDerivAt
  let L : Op := 1 - (integrate : Op) * multiply (D.comp w)
  have hl : IsUnit L :=
    volterra_unit _ (norm_nonneg (D.comp w)) (act_estimate (D.comp w))
  have hu : HasFDerivAt (fun y => b.equation ((u,p),y)) L w := by
    simp only [b.equation_eq h hd]
    exact ((hasFDerivAt_id w).sub ((integrate : Op).hasFDerivAt.comp w hf)).sub_const _
  have hw := (b.equation_smooth.differentiable (by norm_num) ((u,p),w)).hasFDerivAt.comp w
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) (u,p) w)
  exact ⟨unitEquiv L hl,hu.unique hw⟩

theorem local_flow (h : b.agrees u n) (hd : SimpleDisc n R) (p : PhaseState) :
    ∃ W : Initial → Path, ContDiffAt ℝ 3 W (u,p) ∧
      ∀ᶠ z in 𝓝 (u,p), ∀ m : Medium, ∀ d : SimpleDisc m R,
        b.agrees z.1 m → W z = track d z.2 := by
  let w := track hd p
  have hc : ContDiffAt ℝ 3 b.equation ((u,p),w) := b.equation_smooth.contDiffAt
  have hi := b.equation_regular h hd p w
  have hn : (3:ℕ∞ω) ≠ 0 := by norm_num
  have hz : b.equation ((u,p),w) = 0 := by
    unfold w
    rw [b.equation_eq h hd,track_eq,sub_self]
  refine ⟨_,hc.contDiffAt_implicitFunction hn hi,?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction hn hi] with z he
  intro m d hm
  apply track_unique d
  have hy := he.trans hz
  rcases z with ⟨v,q⟩
  rw [b.equation_eq hm d] at hy
  exact sub_eq_zero.mp hy
end Floor

#print axioms Floor.local_flow
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
