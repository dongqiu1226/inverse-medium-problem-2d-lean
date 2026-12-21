import NextB3Symbol
import GeWKBHankelModel

/-! Differentiate the two exact first-order identities for Hankel
orders 0 and 1 after removing the outgoing oscillation. In particular
no estimate is differentiated. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell.Orders
open Helmholtz.Radial (Profile Relations nextD)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.PhaseLift (wave)
open Filter Set
open scoped Real ContDiff Topology
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

def X (H : Profile) (j : ℕ) := iteratedDeriv j (raw H 0)
def Y (H : Profile) (j : ℕ) := iteratedDeriv j (raw H 1)
def u (t : ℝ) : ℂ := (t⁻¹ : ℝ)

def lhs (x y : ℂ) := -Complex.I*x-y
def rhs (t : ℝ) (x y f : ℂ) := x-Complex.I*y-u t*y+f

def Law (H : Profile) (j : ℕ) (F : ℝ → ℂ) :=
  ∀ t : ℝ, 0 < t →
    HasDerivAt (X H j) (lhs (X H j t) (Y H j t)) t ∧
    HasDerivAt (Y H j) (rhs t (X H j t) (Y H j t) (F t)) t

variable {H : Profile} {j : ℕ} {F G : ℝ → ℂ} {t : ℝ}

theorem du (ht : 0 < t) : HasDerivAt u (-(u t)^2) t := by
  have h : HasDerivAt (fun s : ℝ => s⁻¹) (-(t⁻¹)^2) t := by
    simpa [div_eq_mul_inv,inv_pow] using! (hasDerivAt_id' t).inv ht.ne'
  simpa only [u,Complex.ofReal_neg,Complex.ofReal_pow] using! h.ofReal_comp

theorem carrier (t : ℝ) :
    HasDerivAt (fun s => wave (π/4-s)) (-Complex.I*wave (π/4-t)) t := by
  convert! ((((hasDerivAt_id' t).const_sub (π/4)).ofReal_comp).mul_const Complex.I).cexp using 1 <;> try rfl
  unfold wave
  push_cast
  ring

theorem law₀ (h : Relations H) : Law H 0 0 := by
  intro t ht
  simp only [X,Y,iteratedDeriv_zero,Pi.zero_apply]
  constructor
  · convert! (carrier t).mul (h.1 t ht) using 1 <;> try rfl
    unfold lhs raw
    ring
  convert! (carrier t).mul (h.2 0 t ht) using 1 <;> try rfl
  simp only [rhs,raw,u,nextD,Nat.zero_add,Nat.cast_one,Complex.real_smul,one_div]
  ring

theorem Law.identities (h : Law H j F) (ht : 0 < t) :
    X H (j+1) t = lhs (X H j t) (Y H j t) ∧
    Y H (j+1) t = rhs t (X H j t) (Y H j t) (F t) := by
  simp only [X,Y,iteratedDeriv_succ]
  exact ⟨(h t ht).1.deriv,(h t ht).2.deriv⟩

theorem Law.derivatives (h : Law H j F) (ht : 0 < t) :
    HasDerivAt (X H j) (X H (j+1) t) t ∧ HasDerivAt (Y H j) (Y H (j+1) t) t := by
  rw [(h.identities ht).1,(h.identities ht).2]
  exact h t ht

theorem Law.next (h : Law H j F)
    (hf : ∀ t : ℝ, 0 < t → HasDerivAt F (G t - u t ^ 2 * Y H j t) t) :
    Law H (j+1) G := by
  intro t ht
  obtain ⟨hx,hy⟩ := h.derivatives ht
  constructor
  · have he : X H (j+1) =ᶠ[𝓝 t] fun s => lhs (X H j s) (Y H j s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (h.identities hs).1
    exact ((hx.const_mul (-Complex.I)).sub hy).congr_of_eventuallyEq he
  have he : Y H (j+1) =ᶠ[𝓝 t] fun s => rhs s (X H j s) (Y H j s) (F s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (h.identities hs).2
  have hd := (((hx.sub (hy.const_mul Complex.I)).sub ((du ht).mul hy)).add (hf t ht))
  convert! hd.congr_of_eventuallyEq he using 1 <;> try rfl
  unfold rhs
  ring

def f₁ (H : Profile) (t : ℝ) := u t ^ 2 * Y H 0 t
def f₂ (H : Profile) (t : ℝ) := 2*u t ^ 2 * Y H 1 t - 2*u t ^ 3 * Y H 0 t
def f₃ (H : Profile) (t : ℝ) :=
  3*u t ^ 2 * Y H 2 t - 6*u t ^ 3 * Y H 1 t + 6*u t ^ 4 * Y H 0 t

theorem law₁ (h : Relations H) : Law H 1 (f₁ H) := by
  apply (law₀ h).next
  intro t _
  simpa only [f₁,sub_self] using! hasDerivAt_const t (0:ℂ)

theorem law₂ (h : Relations H) : Law H 2 (f₂ H) := by
  apply (law₁ h).next
  intro t ht
  convert! ((du ht).pow 2).mul ((law₀ h).derivatives ht).2 using 1 <;> try rfl
  unfold f₂
  norm_num
  <;> ring

theorem law₃ (h : Relations H) : Law H 3 (f₃ H) := by
  apply (law₂ h).next
  intro t ht
  have h₁ := (((du ht).pow 2).const_mul 2).mul ((law₁ h).derivatives ht).2
  have h₀ := (((du ht).pow 3).const_mul 2).mul ((law₀ h).derivatives ht).2
  convert! h₁.sub h₀ using 1 <;> try rfl
  unfold f₃
  norm_num
  <;> ring

theorem Law.regular (h : Law H j F) (hf : ContinuousOn F (Ioi 0)) (ht : 0 < t) :
    ContDiffAt ℝ 1 (X H j) t ∧ ContDiffAt ℝ 1 (Y H j) t := by
  have hx : DifferentiableOn ℝ (X H j) (Ioi 0) :=
    fun s hs => (h s hs).1.differentiableAt.differentiableWithinAt
  have hy : DifferentiableOn ℝ (Y H j) (Ioi 0) :=
    fun s hs => (h s hs).2.differentiableAt.differentiableWithinAt
  have hr {v : ℝ → ℂ} (hd : DifferentiableOn ℝ v (Ioi 0))
      (hc : ContinuousOn (deriv v) (Ioi 0)) : ContDiffAt ℝ 1 v t := by
    have hu : ContDiffOn ℝ 1 v (Ioi 0) := by
      rw [show (1:WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      simpa [contDiffOn_zero] using And.intro hd hc
    exact hu.contDiffAt (Ioi_mem_nhds ht)
  have hu : ContinuousOn u (Ioi 0) := fun s hs => (du hs).continuousAt.continuousWithinAt
  have hi : ContinuousOn (fun _ : ℝ => Complex.I) (Ioi 0) := continuousOn_const
  have hx' : ContinuousOn (fun s => lhs (X H j s) (Y H j s)) (Ioi 0) :=
    (hi.neg.mul hx.continuousOn).sub hy.continuousOn
  have hy' : ContinuousOn (fun s => rhs s (X H j s) (Y H j s) (F s)) (Ioi 0) :=
    ((hx.continuousOn.sub (hi.mul hy.continuousOn)).sub (hu.mul hy.continuousOn)).add hf
  exact ⟨hr hx (hx'.congr fun s hs => (h s hs).1.deriv),
    hr hy (hy'.congr fun s hs => (h s hs).2.deriv)⟩

theorem regular (h : Relations H) (hj : j ≤ 3) (ht : 0 < t) :
    ContDiffAt ℝ 1 (X H j) t ∧ ContDiffAt ℝ 1 (Y H j) t := by
  have hu : ContinuousOn u (Ioi 0) := fun s hs => (du hs).continuousAt.continuousWithinAt
  have hy {i : ℕ} {f : ℝ → ℂ} (hl : Law H i f) : ContinuousOn (Y H i) (Ioi 0) :=
    fun s hs => (hl s hs).2.continuousAt.continuousWithinAt
  have y₀ := hy (law₀ h)
  have y₁ := hy (law₁ h)
  have y₂ := hy (law₂ h)
  interval_cases j
  · exact (law₀ h).regular continuousOn_const ht
  · exact (law₁ h).regular ((hu.pow 2).mul y₀) ht
  · have hc : ContinuousOn (f₂ H) (Ioi 0) :=
      ((continuousOn_const.mul (hu.pow 2)).mul y₁).sub
        ((continuousOn_const.mul (hu.pow 3)).mul y₀)
    exact (law₂ h).regular hc ht
  have hc : ContinuousOn (f₃ H) (Ioi 0) :=
    (((continuousOn_const.mul (hu.pow 2)).mul y₂).sub
      ((continuousOn_const.mul (hu.pow 3)).mul y₁)).add
        ((continuousOn_const.mul (hu.pow 4)).mul y₀)
  exact (law₃ h).regular hc ht

#print axioms law₃
end Helmholtz.Simple.Upper.Defect.Shell.Orders
end
