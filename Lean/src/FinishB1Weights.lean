import FinishB1Division
import NextB1Uniform

/-! A model-level extension of both endpoint factors. The radial
derivative on the product fixes the medium exactly. In particular
the two polar divisions retain joint C² regularity. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter MeasureTheory
open Helmholtz.Data (Medium Plane)
open Helmholtz.P1S5Polar (Polar)
open Helmholtz.P1S5Symbol (fourth)
open Helmholtz.WFB1.Paths (base line quotient quotient_smooth)
open Jets (r e W b₂)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
attribute [local instance] modelGroup modelSpace
set_option backward.isDefEq.respectTransparency false

def rhoAxis : Input →L[ℝ] ℝ := r.comp (ContinuousLinearMap.snd ℝ Model Polar)
def rhoUnit : Input := (0,e)

theorem quotient_slice {f : Input → ℝ} (hf : ContDiff ℝ 1 f) (u : Model) :
    (fun p => quotient rhoAxis rhoUnit f (u,p)) =
      quotient r e (fun p => f (u,p)) := by
  funext p
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  have hl : line rhoAxis rhoUnit (u,p) t = (u,line r e p t) := by
    apply Prod.ext
    · simp [line,base,rhoUnit]
    · rfl
  have hd : fderiv ℝ (fun y => f (u,y)) (line r e p t) =
      (fderiv ℝ f (u,line r e p t)).comp (ContinuousLinearMap.inr ℝ Model Polar) :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp (line r e p t)
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) u (line r e p t))).fderiv
  dsimp only
  rw [hl,hd] <;> rfl

namespace Floor
variable (b : Floor) {n : Medium} {u : Model}

def speed (z : Input) := Real.sqrt (b.value z.1 z.2.1)
def linear (z : Input) := fderiv ℝ (b.value z.1) z.2.1 z.2.2.2 / (4*b.speed z)
def multiplier (z : Mixed) := (Real.sqrt (Real.sqrt (b.value z.1 z.2)))⁻¹
def weights (z : Input) := b.multiplier (z.1,z.2.1) * b.multiplier (z.1,endPoint z.2)
def remainder := quotient rhoAxis rhoUnit (quotient rhoAxis rhoUnit b.weights)

theorem speed_pos (z : Input) : 0 < b.speed z := Real.sqrt_pos.mpr (b.value_pos _ _)

theorem speed_smooth : ContDiff ℝ 4 b.speed :=
  (b.value_smooth.sqrt (fun _ => (b.value_pos _ _).ne')).comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))

theorem linear_smooth : ContDiff ℝ 3 b.linear := by
  have hd := b.value_derivative.comp (show ContDiff ℝ 3 (fun z : Input => (z.1,z.2.1)) from
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact (hd.clm_apply (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).div
    (contDiff_const.mul (b.speed_smooth.of_le (by norm_num)))
    (fun q => mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (b.speed_pos q).ne')

theorem multiplier_smooth : ContDiff ℝ 4 b.multiplier := by
  have h : ∀ z : Mixed, 0 < Real.sqrt (b.value z.1 z.2) :=
    fun _ => Real.sqrt_pos.mpr (b.value_pos _ _)
  exact ((b.value_smooth.sqrt (fun _ => (b.value_pos _ _).ne')).sqrt
    (fun z => (h z).ne')).inv (fun z => (Real.sqrt_pos.mpr (h z)).ne')

theorem weights_smooth : ContDiff ℝ 4 b.weights :=
  (b.multiplier_smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
    (b.multiplier_smooth.comp (contDiff_fst.prodMk
      ((contDiff_snd.comp ends_smooth).comp contDiff_snd)))

private theorem quotient_twice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : E →L[ℝ] ℝ) (v : E) {f : E → ℝ} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 2 (quotient s v (quotient s v f)) := by
  have h₁ := quotient_smooth s v (n:=3) hf
  exact quotient_smooth s v (n:=2) h₁

theorem remainder_smooth : ContDiff ℝ 2 b.remainder := by
  unfold remainder
  exact quotient_twice rhoAxis rhoUnit b.weights_smooth

theorem speed_eq (h : b.agrees u n) (p : Polar) : b.speed (u,p) = Jets.a n p := by
  unfold agrees at h
  simp only [speed,h,Jets.a]

theorem linear_eq (h : b.agrees u n) (p : Polar) : b.linear (u,p) = Jets.ell n p := by
  have hs := b.speed_eq h p
  unfold agrees at h
  simp only [linear,hs,h,Jets.ell]

theorem remainder_eq (h : b.agrees u n) (p : Polar) : b.remainder (u,p) = b₂ n p := by
  have hw : (fun q => b.weights (u,q)) = W n := by
    unfold agrees at h
    funext q
    simp only [weights,multiplier,h,W,fourth]
  have hq := quotient_smooth rhoAxis rhoUnit (n:=3) b.weights_smooth
  have he := quotient_slice (hq.of_le (by norm_num)) u
  rw [quotient_slice (b.weights_smooth.of_le (by norm_num)) u,hw] at he
  exact congrFun he p

end Floor

variable {A F : Type} [TopologicalSpace A] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {c : A → Model} {f : A → Polar → F} {H : Input → F}

theorem global_chart (h : ContDiff ℝ 2 H) (he : ∀ a p, H (c a,p) = f a p)
    (a : A) (p : Polar) : Chart c 2 f (a,p) :=
  ⟨H,h.contDiffAt,Eventually.of_forall fun z => (he z.1 z.2).symm⟩

#print axioms Floor.remainder_smooth
#print axioms Floor.remainder_eq
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
