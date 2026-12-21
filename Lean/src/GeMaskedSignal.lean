import GeHolderLines

/-!
Section 5, lines 1548–1555. Classification C.
The samples are translated along the same physical boundary
coordinates. Integrating on a small square uses integer dilations
at positive nodes and exact periodicity in both variables.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def periodic2 (w : Phase) (L : ℝ) :=
  (∀ y, Function.Periodic (fun x ↦ w x y) L) ∧ ∀ x, Function.Periodic (w x) L

def moved (w : Phase) (x y s t : ℝ) := w (x+s) (y+t)
def masked (n : ℕ) (w : Phase) (x y a u v : ℝ) := mask n (Along w x y u v) a

variable {w : Phase} {L x y a r : ℝ}

theorem moved_cont (hw : Joint w) (x y : ℝ) : Joint (moved w x y) :=
  hw.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))

theorem moved_period (hp : periodic2 w L) (x y : ℝ) : periodic2 (moved w x y) L := by
  constructor
  · intro v u
    simp only [moved,← add_assoc]
    exact hp.1 (y+v) (x+u)
  · intro u v
    simp only [moved,← add_assoc]
    exact hp.2 (x+u) (y+v)

theorem sq_period (hp : periodic2 w L) : periodic2 (sqP w) L :=
  ⟨fun y x ↦ congrArg (fun t : ℝ ↦ t^2) (hp.1 y x),
    fun x y ↦ congrArg (fun t : ℝ ↦ t^2) (hp.2 x y)⟩

theorem moved_mass (hL : 0 ≤ L) (hw : Joint w) (hp : periodic2 w L) (x y : ℝ) :
    boxMass L (moved w x y) = boxMass L w := by
  let F := fun s ↦ ∫ t in (0:ℝ)..L, w s t
  have hf : Function.Periodic F L := by
    intro s
    have h : w (s+L) = w s := funext (fun v ↦ hp.1 v s)
    unfold F
    rw [h]
  have hg (s : ℝ) : (∫ t in (0:ℝ)..L, moved w x y s t) = F (s+x) := by
    unfold moved F
    rw [add_comm x s]
    have h := translated (joint_left hw (s+x)) (hp.2 (s+x)) y
    simpa only [add_comm y] using h
  unfold boxMass
  simp_rw [hg]
  exact translated (joint_outer hw hL) hf x

theorem sample_energy (hL : 0 ≤ L) (hw : Joint w) (hp : periodic2 w L)
    (hr : 0 ≤ r) (ha : 1 ≤ a) (hs : a*r ≤ L) (x y : ℝ) :
    energy r (stretch w x y a) ≤ 4 * energy L w := by
  let G := moved (sqP w) x y
  have hg : Joint G := moved_cont (joint_sq hw) x y
  have hper := moved_period (sq_period hp) x y
  have hz : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl,hL⟩
  have h := stretch_box hg (fun s t ↦ sq_nonneg _) hr hz hz ha hs
  rw [periodic_box hg hL hper.1 hper.2,moved_mass hL (joint_sq hw) (sq_period hp)] at h
  have he : stretch G 0 0 a = sqP (stretch w x y a) := by
    funext u v
    simp only [stretch,G,moved,zero_add,sqP]
  rw [he] at h
  exact h

theorem masked_cont (hw : Joint w) (n : ℕ) (x y a : ℝ) :
    Joint (masked n w x y a) := by
  induction n generalizing a with
  | zero => exact (stretch_joint hw x y (2*a)).sub (stretch_joint hw x y a)
  | succ n ih => exact (continuous_const.mul (ih a)).sub (ih (2*a))

theorem energy_sub {f g : Phase} (hr : 0 ≤ r) (hf : Joint f) (hg : Joint g)
    (c : ℝ) :
    energy r (fun x y ↦ c*f x y - g x y) ≤ 2*c^2 * energy r f + 2 * energy r g := by
  have hu : Joint (fun x y ↦ c*f x y - g x y) := (continuous_const.mul hf).sub hg
  have h₁ : Joint (fun x y ↦ 2*c^2*sqP f x y) := continuous_const.mul (joint_sq hf)
  have h₂ : Joint (fun x y ↦ 2*sqP g x y) := continuous_const.mul (joint_sq hg)
  change _ ≤ 2*c^2*boxMass r (sqP f) + 2*boxMass r (sqP g)
  rw [← box_scale,← box_scale,← box_add h₁ h₂ hr]
  apply box_mono (joint_sq hu) (sum_joint h₁ h₂) hr
  intro u _ v _
  simp only [sqP]
  nlinarith [sq_nonneg (c*f u v+g u v)]

#print axioms moved_cont
#print axioms moved_period
#print axioms sq_period
#print axioms moved_mass
#print axioms sample_energy
#print axioms masked_cont
#print axioms energy_sub
end Helmholtz.Simple.PhaseLift.Single
end
