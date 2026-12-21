import Helmholtz.P1S5AngularLink
import Helmholtz.P1S5AngularBound

/-!
Class C. Lemma 5.9, source/main.tex 3082–3103.
The angular sign projection is linear on the C¹ graph of the circle.
Only elementary differences will be needed for spatial derivatives.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1300000

def asReal (f : Wave) (x : ℝ) := f (x : Angle)
def Graph (f g : Wave) := ∀ x, HasDerivAt (asReal f) (asReal g x) x
def project (σ : Bool) (f : Wave) : Wave := proj (fourierCoeff f) σ

variable {f g u v : Wave}

theorem asReal_continuous (w : Wave) : Continuous (asReal w) :=
  w.continuous.comp (AddCircle.continuous_mk' _)

theorem asReal_period (w : Wave) : asReal w (2*π) = asReal w 0 := by
  rw [asReal,asReal,AddCircle.coe_period,AddCircle.coe_zero]

theorem Graph.sub (hf : Graph f g) (hu : Graph u v) :
    Graph (f-u) (g-v) := by
  intro x
  exact (hf x).sub (hu x)

theorem Graph.smul (hf : Graph f g) (a : ℝ) :
    Graph (a • f) (a • g) := by
  intro x
  exact (hf x).const_smul a

theorem Graph.sum (hf : Graph f g) (σ : Bool) :
    Summable (fun n => ‖fourierCoeff f (mode σ n)‖) := by
  rw [← unroll f]
  exact (angular_sum (asReal_period f) hf (asReal_continuous g) zero_lt_one σ).1

theorem Graph.bound (hf : Graph f g) (σ : Bool) {h B : ℝ} (hh : 0 < h)
    (hb : ‖f‖ ≤ B) (hg : h*‖g‖ ≤ B) : ‖project σ f‖ ≤ 2*B/√h := by
  refine (proj_norm (hf.sum σ)).trans ?_
  rw [← unroll f]
  exact angular_loss (asReal_period f) hf (asReal_continuous g) hh σ
    (fun x => (f.norm_coe_le_norm _).trans hb)
    (fun x => (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) hh.le).trans hg)

theorem coeff_sub (l : ℤ) (f u : Wave) :
    fourierCoeff (f-u : Wave) l = fourierCoeff f l - fourierCoeff u l :=
  map_sub (extract l) f u

theorem coeff_smul (l : ℤ) (f : Wave) (a : ℝ) :
    fourierCoeff (a • f : Wave) l = a • fourierCoeff f l :=
  map_smul ((extract l).restrictScalars ℝ) a f

theorem Graph.project_sub (hf : Graph f g) (hu : Graph u v) (σ : Bool) :
    project σ (f-u) = project σ f - project σ u := by
  unfold project proj
  rw [← (proj_summable (hf.sum σ)).tsum_sub (proj_summable (hu.sum σ))]
  apply tsum_congr
  intro n
  simp only [series,coeff_sub,sub_smul,Pi.sub_apply]

theorem Graph.project_smul (hf : Graph f g) (a : ℝ) (σ : Bool) :
    project σ (a • f) = a • project σ f := by
  unfold project proj
  rw [← (proj_summable (hf.sum σ)).tsum_const_smul a]
  apply tsum_congr
  intro n
  simp only [series,coeff_smul,smul_assoc]

#print axioms asReal_continuous
#print axioms asReal_period
#print axioms Graph.sub
#print axioms Graph.smul
#print axioms Graph.sum
#print axioms Graph.bound
#print axioms coeff_sub
#print axioms coeff_smul
#print axioms Graph.project_sub
#print axioms Graph.project_smul
end Helmholtz.P1S5Angular
end
