import HourBClip
import HourBFine

/-! main.tex 1690–1718, 1940–1956, 1998–2004.
The backprojection acts on the actual incoming L² data. Two realizations
of the same filtered field are related on the physical contrast. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison
open scoped Real
set_option maxHeartbeats 1400000

def datum (s : Survey) (a b : Medium) := actualTransform s.b a (contrast a b)
def phaseMix (w g : Phase) := w+w+g

structure RayMaps (s : Survey) (A : ℝ) where
  read : Phase →ₗ[ℝ] InData s.b
  project : ℝ → InData s.b →ₗ[ℝ] Contrast
  eval : ℝ → Plane → InData s.b →ₗ[ℝ] ℝ
  kernel : MultiplierProbe s.D A

def RayMaps.sum₂ {s : Survey} {A : ℝ} (p : RayMaps s A) (R : ℝ) :=
  (p.project R).comp p.read

def RayMaps.sumMax {s : Survey} {A : ℝ} (p : RayMaps s A) (R : ℝ) (x : Plane) :=
  (p.eval R x).comp p.read

structure RayMaps.Estimates {s : Survey} {A : ℝ} (p : RayMaps s A) : Prop where
  incoming : ∀ w : Phase, Joint w → ‖p.read w‖ ≤ A*twoNorm (period s.b) w
  low₂ : ∀ R : ℝ, 1 ≤ R → ∀ w : Phase, Joint w →
    ‖p.sum₂ R w‖ ≤ A*(R^((1:ℝ)/2)*twoNorm (period s.b) w)
  lowMax : ∀ R : ℝ, 1 ≤ R → ∀ x, ∀ w : Phase, Joint w →
    ‖p.sumMax R x w‖ ≤ A*(R^((3:ℝ)/2)*twoNorm (period s.b) w)
  middle : ∀ R : ℝ, 1 ≤ R → ∀ w : Phase, firstRegular w → periodic2 w (period s.b) →
    ‖p.sum₂ R w‖ ≤ A*Real.sqrt (twoNorm (period s.b) w*sobOne (period s.b) w)
  gradient : ∀ R : ℝ, 1 ≤ R → ∀ x, ∀ w : Phase, firstRegular w → periodic2 w (period s.b) →
    ‖p.sumMax R x w‖ ≤ A*(R*(twoNorm (period s.b) w+gradientOne (period s.b) w))
  highMax : ∀ R : ℝ, 1 ≤ R → ∀ x, ∀ w : Phase, firstRegular w → periodic2 w (period s.b) →
    ‖p.sumMax R x w‖ ≤ A*(R^((1:ℝ)/2)*sobOne (period s.b) w)

structure RayMaps.OnPair {s : Survey} {A : ℝ} (p : RayMaps s A) (a b : Medium) (m : ℝ) : Prop where
  variation : ∃ g : Phase, firstRegular g ∧ periodic2 g (period s.b) ∧
    datum s a b = p.read (phaseMix (timeGap s a b) g) ∧
    sobOne (period s.b) g ≤ A*energyError a b^((7:ℝ)/6)
  kernel_eq : ∀ R : ℝ, 1 ≤ R → ∀ x,
    p.eval R x (datum s a b) = s.response a b (p.kernel.test R x)
  inverse₂ : ∀ R : ℝ, 1 ≤ R →
    energyError a b ≤ A*(‖p.project R (datum s a b)‖ + weakError a b + R^(-m))
  inverseMax : ∀ R : ℝ, 1 ≤ R → ∀ M : ℝ, 0 ≤ M →
    (∀ x, |p.eval R x (datum s a b)| ≤ M) →
    uniformError a b ≤ A*(M+R^((1:ℝ)/2)*weakError a b+R^(-m))

theorem RayMaps.OnPair.probe {s : Survey} {A m : ℝ} {p : RayMaps s A} {a b : Medium}
    (h : p.OnPair a b m) : ProbeInverse s a b m A := by
  refine ⟨p.kernel,?_⟩
  intro R hr M hm hx
  apply h.inverseMax R hr M hm
  intro x
  rw [h.kernel_eq R hr]
  exact hx x

theorem linear_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Phase →ₗ[ℝ] E) {u v w g : Phase} {x y z B : ℝ}
    (hw : w = u+v) (hu : ‖f u‖ ≤ B*x) (hv : ‖f v‖ ≤ B*y)
    (hg : ‖f g‖ ≤ B*z) : ‖f (phaseMix w g)‖ ≤ 2*B*(x+y+z) := by
  rw [phaseMix,hw,map_add,map_add,map_add]
  have hf := norm_add_le (f u + f v + (f u + f v)) (f g)
  have hi := norm_add_le (f u + f v) (f u + f v)
  linarith only [hf,hi,norm_add_le (f u) (f v),norm_nonneg (f g),hu,hv,hg]

theorem weighted {A M r x z y : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ r) (h : x ≤ A*(r*y))
    (hy : y ≤ M*z) : x ≤ A*M*(r*z) := by
  refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hr) ha).trans_eq ?_)
  ring

theorem unweighted {A M x z y : ℝ} (ha : 0 ≤ A) (h : x ≤ A*y)
    (hy : y ≤ M*z) : x ≤ A*M*z :=
  h.trans ((mul_le_mul_of_nonneg_left hy ha).trans_eq (mul_assoc _ _ _).symm)

theorem RayMaps.three {s : Survey} {a b : Medium} {pA m M t r : ℝ} {p : RayMaps s pA}
    (ha : 0 ≤ pA) (hm : pA ≤ M) (hg : residualScale pA ≤ M)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hx : energyError a b ≤ pA)
    (hi : energyError a b^((11:ℝ)/10) ≤ pA*weakError a b)
    (hs : Decomposition (timeGap s a b) (period s.b) t r m M)
    (hp : p.Estimates) (hq : p.OnPair a b m) :
    ‖datum s a b‖ ≤ 2*(pA*M)*(t*r+t^(m+1)+energyError a b^((7:ℝ)/6)) ∧
    ∀ R : ℝ, 1 ≤ R →
      ‖p.project R (datum s a b)‖ ≤ 2*(pA*M)*(R^((1:ℝ)/2)*(t*r)+t^(m+1/2)+weakError a b) ∧
      ∀ x : Plane, |p.eval R x (datum s a b)| ≤ 2*(pA*M)*
        (R^((3:ℝ)/2)*(t*r)+R*t^(m+1)+R^((1:ℝ)/2)*weakError a b) := by
  obtain ⟨u,v,hw,hu,hv,hv',hu₀,hv₀,hv₁,hv₂⟩ := hs
  obtain ⟨g,hg₀,hg',hd,hg₁⟩ := hq.variation
  have hb := zero_lt_one.trans (s.hd.trans s.hb)
  have hL : 0 ≤ period s.b := by unfold period; positivity
  have hx' : 0 ≤ energyError a b := norm_nonneg _
  have hH := weak_nonneg a b
  have hg₂ := hg₁.trans ((residual_control ha hx' hH hx hi).trans
    (mul_le_mul_of_nonneg_right hg hH))
  have hg₃ := (sob_two hL hg₀).trans
    (hg₁.trans (mul_le_mul_of_nonneg_right hm (by positivity)))
  have hg₄ : Real.sqrt (twoNorm (period s.b) g * sobOne (period s.b) g) ≤ M*weakError a b := by
    have hh : 0 ≤ sobOne (period s.b) g := Real.sqrt_nonneg _
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (sob_two hL hg₀) hh)).trans ?_
    rwa [← sq,Real.sqrt_sq hh]
  rw [hd]
  refine ⟨linear_three p.read hw
    (unweighted ha (hp.incoming u hu) hu₀)
    (unweighted ha (hp.incoming v hv.1) hv₀)
    (unweighted ha (hp.incoming g hg₀.1) hg₃),?_⟩
  intro R hR
  have hr' := zero_lt_one.trans_le hR
  refine ⟨linear_three (p.sum₂ R) hw
    (weighted ha (by positivity) (hp.low₂ R hR u hu) hu₀)
    (unweighted ha (hp.middle R hR v hv hv') hv₂)
    (unweighted ha (hp.middle R hR g hg₀ hg') hg₄),?_⟩
  intro x
  rw [← Real.norm_eq_abs]
  exact linear_three (p.sumMax R x) hw
    (weighted ha (by positivity) (hp.lowMax R hR x u hu) hu₀)
    (weighted ha hr'.le (hp.gradient R hR x v hv hv') hv₁)
    (weighted ha (by positivity) (hp.highMax R hR x g hg₀ hg') hg₂)

#print axioms RayMaps.three
end Helmholtz.Simple.Upper
end
