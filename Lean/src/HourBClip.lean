import HourBObservation

/-! main.tex 1942–1955. Rescale the true clipped functions from
D=η+1/k to η, including the geometric mean used for the L² estimate. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison
open scoped Real

def splitScale (m E : ℝ) := max (2*E) (max (E*2^(m+1)) (E*2^m))

theorem scale_positive {m E : ℝ} (he : 0 < E) : 0 < splitScale m E :=
  (show 0 < 2*E by positivity).trans_le (le_max_left _ _)

theorem sob_two {w : Phase} {L : ℝ} (hl : 0 ≤ L) (hw : firstRegular w) :
    twoNorm L w ≤ sobOne L w :=
  Real.sqrt_le_sqrt ((le_add_of_nonneg_right (energy_nonneg hl hw.2.1)).trans
    (le_add_of_nonneg_right (energy_nonneg hl hw.2.2.1)))

theorem geometric_mean {x y M m t : ℝ} (ht : 0 < t) (hm : 0 ≤ M)
    (hy : 0 ≤ y) (h₁ : x ≤ M*t^(m+1)) (h₂ : y ≤ M*t^m) :
    Real.sqrt (x*y) ≤ M*t^(m+1/2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (mul_le_mul h₁ h₂ hy (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add ht,mul_pow,← Real.rpow_mul_natCast ht.le]
  push_cast
  rw [show (m+1/2)*2 = m+1+m by ring,sq M]

def Decomposition (w : Phase) (L t r m M : ℝ) : Prop :=
  ∃ u v : Phase, w = u+v ∧ Joint u ∧ firstRegular v ∧ periodic2 v L ∧
    twoNorm L u ≤ M*(t*r) ∧ twoNorm L v ≤ M*t^(m+1) ∧
    twoNorm L v + gradientOne L v ≤ M*t^(m+1) ∧
    Real.sqrt (twoNorm L v*sobOne L v) ≤ M*t^(m+1/2)

theorem clipped_data {m E k L t M : ℝ} {w : Phase} (hl : 0 ≤ L) (hm : 5 ≤ m)
    (hk : 0 < k) (he : 0 < E) (ht : k⁻¹ ≤ t) (hu : splitScale m E ≤ M)
    (hw : periodic2 w L) (hs : SplitAt L k (t+k⁻¹) m E w) :
    Decomposition w L t k⁻¹ m M := by
  have ht₀ := (inv_pos.mpr hk).trans_le ht
  have hM := (scale_positive he).trans_le hu
  have hr : 0 < t+k⁻¹ := by positivity
  have hr' : t+k⁻¹ ≤ 2*t := by linarith
  have hE₁ : 2*E ≤ M := (le_max_left _ _).trans hu
  have hE₂ : E*2^(m+1) ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hE₃ : E*2^m ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have scale {p : ℝ} (hp : 0 ≤ p) (h : E*2^p ≤ M) :
      E*(t+k⁻¹)^p ≤ M*t^p := by
    have hx := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hr' hp) he.le
    rw [Real.mul_rpow (by norm_num) ht₀.le,← mul_assoc] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right h (by positivity))
  obtain ⟨u,v,hx,h₁,h₂,hsp,hy,hz,hb⟩ := hs
  have hp : periodic2 v L := by
    rcases hsp with h|h
    · rw [h.2]
      exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
    rw [h.2]
    constructor
    · intro y x
      simp only [leftOver,lifted,Pi.sub_apply,hw.1 y x]
    · intro x y
      simp only [leftOver,lifted,Pi.sub_apply,hw.2 x y]
  have hg : 0 ≤ gradientOne L v :=
    box_nonneg hl h₂.gradient (fun _ _ ↦ Real.sqrt_nonneg _)
  have hz' := hz.trans (scale (by linarith) hE₂)
  have hv := (le_add_of_nonneg_right hg).trans hz'
  refine ⟨u,v,hx,h₁,h₂,hp,hy.trans ?_,hv,hz',
    geometric_mean ht₀ hM.le (Real.sqrt_nonneg _) hv (hb.trans (scale (by linarith) hE₃))⟩
  rw [div_eq_mul_inv]
  calc
    _ ≤ E*(2*t)*k⁻¹ := by gcongr
    _ = (2*E)*(t*k⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hE₁ (by positivity)

def residualScale (A : ℝ) := A*A^((1:ℝ)/15)*A

theorem residual_control {A X H : ℝ} (ha : 0 ≤ A) (hx : 0 ≤ X) (hh : 0 ≤ H)
    (hb : X ≤ A) (hi : X^((11:ℝ)/10) ≤ A*H) :
    A*X^((7:ℝ)/6) ≤ residualScale A*H := by
  have hpow : X^((7:ℝ)/6) = X^((1:ℝ)/15)*X^((11:ℝ)/10) := by
    rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
    norm_num
  rw [hpow,residualScale,mul_assoc _ A H,mul_assoc A]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.rpow_le_rpow hx hb (by norm_num)) hi (by positivity) (by positivity)) ha

#print axioms clipped_data
#print axioms residual_control
end Helmholtz.Simple.Upper
end
