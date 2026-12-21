import Helmholtz.P1S4Composition
import Helmholtz.P1S4Link

/-! Lemma 4.7, C. Apply the bounds to θ / √(m n) with
positive m,n. The first multiplier follows by setting n = m. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.Interfaces
open scoped ContDiff SchwartzMap
namespace Helmholtz.P1S4Budget

abbrev Domain := (ℝ × ℝ) × ℂ

def formula (p : Domain) := p.2 / (Real.sqrt (p.1.1*p.1.2):ℂ)

def positive : Set Domain := {p | 0 < p.1.1*p.1.2}

def factor (m n : ℝ → Plane → ℝ) (θ : Plane → ℂ) (h : ℝ) (x : Plane) :=
  formula ((m h x,n h x),θ x)

theorem formula_smooth : ContDiffOn ℝ ∞ formula positive := by
  have h : ContDiffOn ℝ ∞ (fun p : Domain => p.1.1*p.1.2) positive := by fun_prop
  have h' : ∀ p ∈ positive, p.1.1 * p.1.2 ≠ 0 := fun p hp => (show 0 < p.1.1*p.1.2 from hp).ne'
  have hs := h.sqrt h'
  have hi := hs.inv fun p hp => (Real.sqrt_pos.mpr hp).ne'
  have hc : ContDiffOn ℝ ∞ (fun p : Domain => p.2) positive := by fun_prop
  unfold formula
  simpa only [Pi.inv_apply,div_eq_mul_inv,Function.comp_def,Complex.ofRealCLM_apply,
    Complex.ofReal_inv] using hc.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hi)

theorem factor_derivatives {m n : ℝ → Plane → ℝ} (hm : Smoothing m) (hn : Smoothing n)
    (θ : 𝓢(Plane,ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (factor m n θ h) ∧
      ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j (factor m n θ h) x‖ ≤ C*h^(-(39/40:ℝ)*(j:ℝ)) := by
  obtain ⟨a,b,ha,_,h₁⟩ := P1S4Representation.elliptic hm hn
  obtain ⟨D,_,h₂⟩ := θ.decay 0 0
  let K : Set Domain := (Icc a b ×ˢ Icc a b) ×ˢ Metric.closedBall 0 D
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hi : K ⊆ positive :=
    fun p hp => mul_pos (ha.trans_le hp.1.1.1) (ha.trans_le hp.1.2.1)
  have ho : IsOpen positive := isOpen_lt continuous_const
    (show Continuous fun p : Domain => p.1.1*p.1.2 by fun_prop)
  refine (((smooth hm).prod (smooth hn)).prod (cutoff θ)).compose
    ho hK hi formula_smooth ?_ N
  filter_upwards [h₁] with h h₃ x
  refine ⟨h₃ x,?_⟩
  simpa [Metric.mem_closedBall,dist_zero_right] using h₂ x

theorem support (m n : ℝ → Plane → ℝ) (θ : Plane → ℂ) (h : ℝ) :
    tsupport (factor m n θ h) ⊆ tsupport θ := by
  apply closure_mono
  intro x hx
  change factor m n θ h x ≠ 0 at hx
  change θ x ≠ 0
  intro hx'
  exact hx (by simp [factor,formula,hx'])

theorem diagonal {m : ℝ → Plane → ℝ} (hm : Smoothing m) (θ : Plane → ℂ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), factor m m θ h = fun x => θ x / (m h x : ℂ) := by
  obtain ⟨a,_,ha,_,h₁⟩ := hm.1
  filter_upwards [h₁] with h h₂
  ext x : 1
  simp only [factor,formula,Real.sqrt_mul_self (ha.le.trans (h₂.2 x).1)]

#print axioms formula_smooth
#print axioms factor_derivatives
#print axioms support
#print axioms diagonal
end Helmholtz.P1S4Budget
end
