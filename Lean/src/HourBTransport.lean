import WFB1Convolution
import HourBGluing

/-! Quantitative gluing on the collar of the point source. The order-one
derivative of the physical unsmoothed correction need not be Hölder
continuous. The convolution estimate for the transport derivative and
the directional bound give the two required quantities separately. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration (basisVec)
open Helmholtz.Concentration.Virial (LocalWeight)
open Helmholtz.Concentration.BTwo (grad)
open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Paper.WKB
open MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff
set_option maxHeartbeats 1600000

structure Transport where
  w : ScalarField
  M : ℝ
  D : ℝ
  r : ℝ
  hm : 0 ≤ M
  hd : 0 ≤ D
  hr : 0 < r
  weight : LocalWeight w 1
  smooth : ContDiff ℝ ∞ w

structure Beam where
  φ : ScalarField
  a : ScalarField
  b : ScalarField
  Y : Velocity
  smooth : ContDiff ℝ 1 b

def ε (k : ℝ) := (Real.sqrt k)⁻¹

def Beam.smoothed (p : Beam) (d : Transport) (k : ℝ) := blend d.w p.b (ε k)

def Beam.field (p : Beam) (d : Transport) (k : ℝ) := ansatz p.φ p.a (p.smoothed d k) k

structure Prepared (d : Transport) (p : Beam) (n : Medium) (k : ℝ) (x : Plane) : Prop where
  jets : TransportData p.Y p.b x (ε k) d.M
  phase : LocalC p.φ x
  principal : LocalC p.a x
  gradEq : p.Y x = grad p.φ x
  eikonal : ‖p.Y x‖^2 = n.n x
  lap : |laplace p.φ x| ≤ d.M
  first : transfer p.Y (laplace p.φ x) p.a x = 0
  next : transfer p.Y (laplace p.φ x) p.b x = -laplace p.a x

def Transport.core (d : Transport) := 2*transportCost d.M+d.M*d.M+4*d.M*derivativeMass d.w
def Transport.collar (d : Transport) (N : ℝ) := N + 2*d.M
def Transport.total (d : Transport) (N : ℝ) :=
  max d.core (patchCost d.D 1 (d.collar N) d.core)

variable {k N : ℝ} {n : Medium} {d : Transport} {p : Beam} {x y : Plane}

theorem ε_pos (hk : 0 < k) : 0 < ε k := inv_pos.mpr (Real.sqrt_pos.mpr hk)
theorem ε_le (hk : 1 ≤ k) : ε k ≤ 1 :=
  inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hk)
theorem ε_scaled (hk : 0 < k) : k*ε k^2 = 1 := by
  rw [ε,inv_pow,Real.sq_sqrt hk.le,mul_inv_cancel₀ hk.ne']

theorem Transport.core_nonneg (d : Transport) : 0 ≤ d.core := by
  have h := d.hm
  have hw := derivative_mass_nonneg d.w
  unfold core transportCost
  positivity

theorem Transport.total_nonneg (d : Transport) (N : ℝ) : 0 ≤ d.total N :=
  d.core_nonneg.trans (le_max_left _ _)

theorem Prepared.smooth (h : Prepared d p n k x) (hk : 0 < k) :
    LocalC (p.smoothed d k) x := by
  have he := (Helmholtz.Paper.WKB.WFB1.convolution_rules d.w p.b d.smooth d.weight.compact p.smooth _ (ε_pos hk)).1
  exact Eventually.of_forall (fun _ ↦ (he.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt)

theorem Prepared.field (h : Prepared d p n k x) (hk : 0 < k) :
    LocalC (p.field d k) x := h.phase.wave h.principal (h.smooth hk) k

theorem Prepared.error (h : Prepared d p n k x) (hk : 0 < k) :
    ‖negativeHelmholtz n.n k (p.field d k) x‖ ≤ d.core*ε k := by
  rw [ε,← div_eq_mul_inv]
  exact wkb_core Helmholtz.Paper.WKB.WFB1.convolution_rules d.weight d.smooth p.smooth hk d.hm h.jets
    h.phase h.principal h.gradEq h.eikonal h.lap h.first h.next

theorem Prepared.replacement (h : Prepared d p n k x) (hk : 0 < k) :
    |p.smoothed d k x-p.b x| ≤ d.M*ε k :=
  blend_error d.weight p.smooth.continuous (ε_pos hk) d.hm h.jets

theorem Prepared.derivative (h : Prepared d p n k x) (hk : 1 ≤ k) (hn : 0 ≤ N)
    (i : Fin 2) : |dirOne (p.smoothed d k) x i-dirOne p.b x i| ≤ d.collar N/ε k := by
  have h₁ := ε_pos (zero_lt_one.trans_le hk)
  have h₂ := ε_le hk
  have hu : ‖basisVec i‖ = 1 := by
    have hh : ‖basisVec i‖^2 = 1 := by
      rw [coord_norm]
      fin_cases i <;> simp [basisVec]
    nlinarith [norm_nonneg (basisVec i)]
  have h₃ := blend_gradient Helmholtz.Paper.WKB.WFB1.convolution_rules d.weight d.smooth p.smooth h₁ h.jets (basisVec i)
  have h₄ := (h.jets.2.2 x (by simp [h₁.le])).2.1
  have h₅ := ((fderiv ℝ p.b x).le_opNorm (basisVec i)).trans
    (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))
  rw [Real.norm_eq_abs,hu,mul_one] at h₅
  rw [hu,mul_one] at h₃
  have hm := d.hm
  refine (abs_sub _ _).trans ((add_le_add h₃ h₅).trans ?_)
  rw [le_div_iff₀ h₁]
  exact (mul_le_of_le_one_right (by positivity) h₂).trans
    (by unfold Transport.collar; linarith)

theorem Prepared.transition {χ : ScalarField} {u : Wave}
    (h : Prepared d p n k x) (hk : 1 ≤ k) (hn : 0 ≤ N)
    (hχ : LocalC χ x) (hu : LocalC u x) (ha : negativeHelmholtz n.n k u x = 0)
    (h₀ : |χ x| ≤ 1) (h₁ : |laplace χ x| ≤ d.D) (h₂ : ∀ i, |dirOne χ x i| ≤ d.D)
    (h₃ : ∀ i, |dirOne p.φ x i| ≤ 1) (h₄ : CollarData p.φ p.a p.b u N k x) :
    ‖negativeHelmholtz n.n k (patch χ (p.field d k) u) x‖ ≤ d.total N*ε k := by
  have hk' := zero_lt_one.trans_le hk
  have he := ε_pos hk'
  have hM := d.hm
  have hm : 0 ≤ d.collar N := by unfold Transport.collar; positivity
  have hn' : N ≤ d.collar N := le_add_of_nonneg_right (by positivity)
  have ha' : d.M ≤ d.collar N := by unfold Transport.collar; linarith
  have ht : CollarData p.φ p.a p.b u (d.collar N) k x :=
    ⟨h₄.1.trans (div_le_div_of_nonneg_right hn' (sq_nonneg _)),
      fun i ↦ (h₄.2 i).trans (div_le_div_of_nonneg_right hn' hk'.le)⟩
  obtain ⟨hsize,hder⟩ := patch_size h.phase h.principal.diff (h.smooth hk').diff
    (p.smooth.differentiable one_ne_zero x) hk' he (ε_le hk) (ε_scaled hk') hm
    zero_le_one ht h₃ ((h.replacement hk').trans (mul_le_mul_of_nonneg_right ha' he.le))
    (h.derivative hk hn)
  exact (patch_bound hχ (h.field hk') hu ha (h.error hk') hm d.hd he (ε_le hk)
    h₀ h₁ h₂ hsize hder).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)

#print axioms Prepared.error
#print axioms Prepared.transition
end Helmholtz.Simple.Upper.Defect
end
