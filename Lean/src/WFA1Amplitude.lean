import WFA1JetBudget

/-! Lemma 4.2. Conjugate the shifted second-order operator by a plane wave.
An iteration consumes two derivatives and gains one factor h*R. -/
noncomputable section
open Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.WFA1

abbrev Amp := Plane → ℂ

def trace₂ (u v : Plane) (f : Amp) : Amp :=
  direction u (direction u f) + direction v (direction v f)

def lower (h : ℝ) (u v ξ : Plane) (f : Amp) : Amp :=
  (-2 * Complex.I * (h:ℂ)) • direction ξ f + (-(h:ℂ)^2) • trace₂ u v f

def advance (h : ℝ) (u v ξ : Plane) (d b f : Amp) : Amp :=
  d * f + b * lower h u v ξ f

variable {N : ℕ} {R A B D h L : ℝ} {f b d : Amp} {x u v ξ : Plane}

theorem Budget.trace (hf : Budget (N+2) R A f x) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Budget N R (2*A*R^2) (trace₂ u v f) x := by
  have hd := ((hf.diff u).diff u).add ((hf.diff v).diff v)
  rw [hu,hv] at hd
  exact hd.adjust le_rfl (by apply le_of_eq; ring)

theorem Budget.lower (hf : Budget (N+2) R A f x) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hξ : ‖ξ‖ ≤ L) (hh : 0 ≤ h) (hs : h*R ≤ 1) :
    Budget N R ((2*L+2)*A*(h*R)) (WFA1.lower h u v ξ f) x := by
  have hR := hf.cost
  have hA := hf.bound
  have ht := (((hf.diff ξ).adjust (M:=N) (Nat.le_succ _) le_rfl).scale
    (-2 * Complex.I * (h:ℂ))).add ((hf.trace hu hv).scale (-(h:ℂ)^2))
  apply ht.adjust le_rfl
  simp only [norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh,
    Complex.norm_I,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,mul_one]
  have h₁ := mul_le_mul_of_nonneg_right hξ (by positivity : 0 ≤ 2*A*(h*R))
  have h₂ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*A*(h*R))
  linarith only [h₁,h₂]

theorem Budget.advance (hf : Budget (N+2) R A f x) (hd : Budget N R (D*(h*R)) d x)
    (hb : Budget N R B b x) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hξ : ‖ξ‖ ≤ L) (hh : 0 ≤ h) (hs : h*R ≤ 1) :
    Budget N R ((2^N * (D+B*(2*L+2)))*A*(h*R)) (WFA1.advance h u v ξ d b f) x := by
  have ht := (hd.product (hf.adjust (M:=N) (by omega) le_rfl)).add
    (hb.product (hf.lower hu hv hξ hh hs))
  exact ht.adjust le_rfl (by apply le_of_eq; ring)

#print axioms Budget.trace
#print axioms Budget.lower
#print axioms Budget.advance
end Helmholtz.WFA1
end
