import NextB3Charts

/-! main.tex 1770 and 1811–1816. Spatial mean value and Taylor
estimates for each arclength derivative. These operations use respectively
one spatial and four arclength derivatives, or two and three. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1200000

variable {f g : ℝ → ℝ} {H J M D σ : ℝ} {n j : ℕ}
  {F : Optics} {q : PairX} {x y : Plane}

theorem iter_ctrl (hf : Controlled n H f) (hj : j ≤ n) :
    Controlled (n-j) H (iteratedDeriv j f) := by
  induction j generalizing n f with
  | zero => simpa using hf
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ',Nat.succ_sub_succ_eq_sub]
      exact ih (ctrl_next hf) (by omega)

theorem shrink_ctrl (hf : Controlled n H f)
    (h : ∀ j ≤ n, ∀ t, |iteratedDeriv j f t| ≤ M) : Controlled n M f := by
  induction n generalizing f with
  | zero =>
    rw [Controlled]
    exact ⟨hf.cont,fun t => by simpa using h 0 le_rfl t⟩
  | succ n ih =>
    rw [Controlled]
    refine ⟨ctrl_diff hf,ih hf.down (fun j hj => h j (by omega)),ih (ctrl_next hf) ?_⟩
    intro j hj t
    rw [← iteratedDeriv_succ']
    exact h (j+1) (by omega) t

theorem iter_scale (hf : Controlled n H f) (hj : j ≤ n) (σ : ℝ) :
    iteratedDeriv j (scaleBy σ f) = scaleBy σ (iteratedDeriv j f) := by
  induction j generalizing n f with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ',scale_d σ (ctrl_diff hf),iteratedDeriv_succ']
      exact ih (ctrl_next hf) (by omega)

theorem iter_minus (hf : Controlled n H f) (hg : Controlled n J g) (hj : j ≤ n) :
    iteratedDeriv j (fun x => f x-g x) = fun t => iteratedDeriv j f t-iteratedDeriv j g t := by
  induction j generalizing n f g with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ',minus_d (ctrl_diff hf) (ctrl_diff hg),
        iteratedDeriv_succ',iteratedDeriv_succ']
      exact ih (ctrl_next hf) (ctrl_next hg) (by omega)

def slab (F : Optics) (j : ℕ) (t : ℝ) (x : Plane) := iteratedDeriv j (F.travel x) t

def unitSecant (q : PairX) := (gapRadius q)⁻¹ • (q.1-q.2)
def firstModel (F : Optics) (q : PairX) (t : ℝ) :=
  fderiv ℝ (slab F 0 t) q.1 (unitSecant q)

theorem secant_norm (hq : Distinct D q) : ‖unitSecant q‖ = 1 := by
  rw [unitSecant,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hq.gap]
  exact inv_mul_cancel₀ hq.gap.ne'

def InDisk (D : ℝ) := ball (0:Plane) D

def FirstSpace (D H : ℝ) (f : Plane → ℝ) :=
  ∀ x ∈ InDisk D, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ H

def SecondSpace (D H : ℝ) (f : Plane → ℝ) :=
  ∀ x ∈ InDisk D, DifferentiableAt ℝ (fderiv ℝ f) x ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H

theorem spatial_one {f : Plane → ℝ} (hf : FirstSpace D H f)
    (hx : x ∈ InDisk D) (hy : y ∈ InDisk D) :
    |f x-f y| ≤ H*‖x-y‖ :=
  (convex_ball (0:Plane) D).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).1) (fun z hz => (hf z hz).2) hy hx

theorem spatial_two {f : Plane → ℝ} (hf : FirstSpace D H f) (hg : SecondSpace D H f)
    (hx : x ∈ InDisk D) (hy : y ∈ InDisk D) :
    |f x-f y-fderiv ℝ f x (x-y)| ≤ H*‖x-y‖^2 := by
  let G := fun z => f z - fderiv ℝ f x (z-x)
  let E := InDisk D ∩ closedBall x ‖x-y‖
  have hh (z : Plane) (hz : z ∈ E) :
      HasFDerivAt G (fderiv ℝ f z - fderiv ℝ f x) z := by
    have hl := (fderiv ℝ f x).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const x)
    simpa [G,Function.comp_def,Pi.sub_def] using ((hf z hz.1).1.hasFDerivAt.sub hl)
  have h0 := (norm_nonneg _).trans (hf x hx).2
  have hb (z : Plane) (hz : z ∈ E) : ‖fderiv ℝ G z‖ ≤ H*‖x-y‖ := by
    rw [(hh z hz).fderiv]
    have ht : dist z x ≤ ‖x-y‖ := hz.2
    rw [dist_eq_norm] at ht
    exact ((convex_ball (0:Plane) D).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hg w hw).1) (fun w hw => (hg w hw).2) hx hz.1).trans
      (mul_le_mul_of_nonneg_left ht h0)
  have h₁ : x ∈ E := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have h₂ : y ∈ E := ⟨hy,by rw [mem_closedBall,dist_eq_norm,norm_sub_rev]⟩
  have ht : Convex ℝ E := (convex_ball _ _).inter (convex_closedBall _ _)
  have hi := ht.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hh z hz).differentiableAt) hb h₂ h₁
  rw [show G x-G y=f x-f y-fderiv ℝ f x (x-y) by
    simp only [G,sub_self,map_zero,sub_zero,← neg_sub x y,map_neg]; ring,
    Real.norm_eq_abs,mul_assoc,← sq] at hi
  exact hi

structure Mixed (F : Optics) (D H : ℝ) : Prop where
  travel : ∀ x ∈ InDisk D, Controlled 5 H (F.travel x)
  one : ∀ j ≤ 4, ∀ t, FirstSpace D H (slab F j t)
  two : ∀ j ≤ 3, ∀ t, SecondSpace D H (slab F j t)
  first : ∀ q, Distinct D q → Controlled 3 H (firstModel F q)
  swap : ∀ q, Distinct D q → ∀ j ≤ 3, ∀ t,
    iteratedDeriv j (firstModel F q) t = fderiv ℝ (slab F j t) q.1 (unitSecant q)

namespace Mixed
variable (h : Mixed F D H) (hq : Distinct D q)
include h hq

theorem reduced_iter (hj : j ≤ 5) (t : ℝ) :
    iteratedDeriv j (reducedPhase F q) t =
      (slab F j t q.1 - slab F j t q.2)/gapRadius q := by
  have hx := h.travel _ hq.1
  have hy := h.travel _ hq.2.1
  have he : reducedPhase F q =
      scaleBy (gapRadius q)⁻¹ (fun x => F.travel q.1 x-F.travel q.2 x) := by
    funext x
    rw [reducedPhase,Optics.phase,scaleBy,div_eq_mul_inv,mul_comm]
  rw [he,iter_scale (ctrl_minus hx hy) hj,iter_minus hx hy hj,scaleBy,div_eq_mul_inv,mul_comm]
  rfl

theorem fourth : Controlled 4 H (reducedPhase F q) := by
  apply shrink_ctrl (reduced_high hq.gap (h.travel _ hq.1) (h.travel _ hq.2.1)).down
  intro j hj t
  rw [h.reduced_iter hq (by omega),abs_div,abs_of_pos hq.gap,div_le_iff₀ hq.gap]
  exact spatial_one (h.one j hj t) hq.1 hq.2.1

theorem taylor :
    Controlled 3 (H*gapRadius q) (fun x => reducedPhase F q x - firstModel F q x) := by
  have hf := (h.fourth hq).down
  have hg := h.first q hq
  apply shrink_ctrl (ctrl_minus hf hg)
  intro j hj t
  rw [iter_minus hf hg hj]
  dsimp only
  rw [h.reduced_iter hq (by omega),h.swap q hq j hj,
    unitSecant,map_smul,smul_eq_mul,mul_comm (gapRadius q)⁻¹,← div_eq_mul_inv,
    ← sub_div,abs_div,abs_of_pos hq.gap,div_le_iff₀ hq.gap,mul_assoc,← sq]
  exact spatial_two (h.one j (by omega) t) (h.two j hj t) hq.1 hq.2.1
end Mixed
#print axioms spatial_two
#print axioms Mixed.fourth
#print axioms Mixed.taylor
end Helmholtz.Simple.Upper.Adaptive
end
