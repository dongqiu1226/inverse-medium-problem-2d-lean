import Helmholtz.P1S5AngularCommute
import Helmholtz.P1S5AngularSpatial

/-!
Class C. Lemma 5.9, source/main.tex 3082–3103.
Pass the scale-weighted derivative bounds through a projection. Each
derivative of the projected phase uses precisely one more derivative
of the unprojected function.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1350000

def Stack (f : ℕ → Wave) (K : ℕ) :=
  ∀ j ≤ K, Graph (f j) (f (j+1))

def Size (f : ℕ → Wave) (K : ℕ) (h p B : ℝ) :=
  ∀ j ≤ K, ‖f j‖ ≤ B*h^(p-(j:ℝ))

variable {f g : ℕ → Wave} {K k : ℕ} {h p B : ℝ}

theorem Stack.sub (hf : Stack f K) (hg : Stack g K) :
    Stack (fun i => f i-g i) K :=
  fun i hi => (hf i hi).sub (hg i hi)

theorem Stack.derivative (hf : Stack f K) (σ : Bool) (hk : k ≤ K) :
    iteratedDeriv k (asReal (project σ (f 0))) = asReal (project σ (f k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih (by omega)]
    funext x
    exact ((hf k (by omega)).angle (hf (k+1) hk) σ x).deriv

theorem shift_size (hh : 0 < h) (k : ℕ) (p B : ℝ) :
    h*(B*h^(p-((k+1:ℕ):ℝ))) = B*h^(p-(k:ℝ)) := by
  rw [mul_left_comm,show h*h^(p-((k+1:ℕ):ℝ)) = h^(1+(p-((k+1:ℕ):ℝ))) by
    rw [Real.rpow_add hh,Real.rpow_one]]
  push_cast
  ring_nf

theorem loss_size (hh : 0 < h) (k : ℕ) (p B : ℝ) :
    2*(B*h^(p-(k:ℝ)))/√h = 2*B*h^(p-1/2-(k:ℝ)) := by
  rw [Real.sqrt_eq_rpow,← mul_assoc,mul_div_assoc,← Real.rpow_sub hh]
  ring_nf

theorem project_size (hf : Stack f K) (hb : Size f (K+1) h p B)
    (hh : 0 < h) (σ : Bool) :
    Size (fun j => project σ (f j)) K h (p-1/2) (2*B) := by
  intro k hk
  have hu : h*‖f (k+1)‖ ≤ B*h^(p-(k:ℝ)) :=
    (mul_le_mul_of_nonneg_left (hb (k+1) (by omega)) hh.le).trans_eq (shift_size hh k p B)
  exact ((hf k hk).bound σ hh (hb k (by omega)) hu).trans_eq (loss_size hh k p B)

theorem projected_jet (hf : Stack f K) (hb : Size f (K+1) h p B)
    (hh : 0 < h) (σ : Bool) (hk : k ≤ K) (θ : ℝ) :
    ‖iteratedDeriv k (asReal (project σ (f 0))) θ‖ ≤ 2*B*h^(p-1/2-(k:ℝ)) := by
  rw [hf.derivative σ hk]
  exact ((project σ (f k)).norm_coe_le_norm _).trans (project_size hf hb hh σ k hk)

theorem projected_sub (hf : Stack f K) (hg : Stack g K) (σ : Bool) :
    (fun θ => asReal (project σ (f 0)) θ - asReal (project σ (g 0)) θ) =
      asReal (project σ (f 0-g 0)) := by
  rw [(hf 0 (by omega)).project_sub (hg 0 (by omega))]
  rfl

#print axioms Stack.sub
#print axioms Stack.derivative
#print axioms shift_size
#print axioms loss_size
#print axioms project_size
#print axioms projected_jet
#print axioms projected_sub
end Helmholtz.P1S5Angular
end
