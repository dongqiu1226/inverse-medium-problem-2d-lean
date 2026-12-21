import FinishB3HankelRate

/-! The leading and next coefficient cancel in the second derivative.
This gives all orders through two, a preliminary third-derivative
estimate and the faster rate of the third equation's source. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Shell.Orders
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.WKB
open Filter Set
open scoped Real
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1024

variable {H : Profile}

def sumI (H : Profile) (t : ℝ) := Y H 0 t + Complex.I * X H 0 t
def tailI (H : Profile) (t : ℝ) := sumI H t - u t * X H 0 t/2

theorem cancel (hh : TwoOrders H) :
    Rate 0 (X H 0) ∧ Rate 0 (Y H 0) ∧ Rate 1 (sumI H) ∧ Rate 2 (tailI H) := by
  obtain ⟨h₀,h₁⟩ := two_errors hh
  have hd : Rate 1 (fun t => root t-X H 0 t) := by
    apply (((root_rate.weight 1).scale (Complex.I/8)).sub (h₀.lower (by decide : 1 ≤ 2))).transfer
    intro t _
    unfold e₀
    ring
  have hx : Rate 0 (X H 0) := by
    apply (root_rate.sub (hd.lower (by decide))).transfer
    intro t _
    ring
  have hmix : Rate 2 (fun t => sumI H t - u t * root t/2) := by
    apply (h₁.add (h₀.scale Complex.I)).transfer
    intro t _
    unfold sumI e₀ e₁
    ring_nf
    <;> simp only [Complex.I_sq]
    <;> ring
  have hs : Rate 1 (sumI H) := by
    apply ((hmix.lower (by decide : 1 ≤ 2)).add ((root_rate.weight 1).scale (1/2))).transfer
    intro t _
    ring
  have hy : Rate 0 (Y H 0) := by
    apply ((hs.lower (by decide : 0 ≤ 1)).sub (hx.scale Complex.I)).transfer
    intro t _
    unfold sumI
    ring
  refine ⟨hx,hy,hs,?_⟩
  apply (hmix.add ((hd.weight 1).scale (1/2))).transfer
  intro t _
  unfold tailI
  ring

theorem sharp_two (h : Relations H) (hh : TwoOrders H) :
    Rate 0 (X H 0) ∧ Rate 0 (Y H 0) ∧ Rate 1 (X H 1) ∧ Rate 1 (Y H 1) ∧
      Rate 2 (X H 2) ∧ Rate 2 (Y H 2) := by
  obtain ⟨hx,hy,hs,ht⟩ := cancel hh
  have h₁ : Rate 1 (X H 1) := by
    apply (hs.scale (-1)).transfer
    intro t hp
    rw [((law₀ h).identities hp).1]
    unfold lhs sumI
    ring
  have h₂ : Rate 1 (Y H 1) := by
    apply ((hs.scale (-Complex.I)).sub (hy.weight 1)).transfer
    intro t hp
    rw [((law₀ h).identities hp).2]
    simp only [rhs,sumI,Pi.zero_apply]
    ring_nf
    <;> simp only [Complex.I_sq]
    <;> ring
  have h₃ : Rate 2 (X H 2) := by
    apply ((ht.scale (2*Complex.I)).add (hs.weight 1)).transfer
    intro t hp
    rw [((law₁ h).identities hp).1,((law₀ h).identities hp).1,((law₀ h).identities hp).2]
    simp only [lhs,rhs,tailI,sumI,Pi.zero_apply]
    ring_nf
    <;> simp only [Complex.I_sq]
    <;> ring
  refine ⟨hx,hy,h₁,h₂,h₃,?_⟩
  apply (((h₃.scale Complex.I).sub (h₂.weight 1)).add (hy.weight 2)).transfer
  intro t hp
  rw [((law₁ h).identities hp).2,((law₁ h).identities hp).1]
  unfold lhs rhs f₁
  ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

theorem rough_three (h : Relations H) (hh : TwoOrders H) :
    Rate 2 (X H 3) ∧ Rate 2 (Y H 3) ∧ Rate 4 (f₃ H) := by
  obtain ⟨_,hy,_,hy₁,hx₂,hy₂⟩ := sharp_two h hh
  have hf : Rate 3 (f₂ H) := by
    apply (((hy₁.weight 2).scale 2).sub ((hy.weight 3).scale 2)).transfer
    intro t _
    unfold f₂
    ring
  refine ⟨?_,?_,?_⟩
  · apply ((hx₂.scale (-Complex.I)).sub hy₂).transfer
    intro t hp
    exact ((law₂ h).identities hp).1
  · apply (((hx₂.sub (hy₂.scale Complex.I)).sub
      ((hy₂.weight 1).lower (by decide : 2 ≤ 3))).add (hf.lower (by decide))).transfer
    intro t hp
    rw [((law₂ h).identities hp).2]
    simp only [rhs,pow_one]
  apply ((((hy₂.weight 2).scale 3).sub ((hy₁.weight 3).scale 6)).add
    ((hy.weight 4).scale 6)).transfer
  intro t _
  unfold f₃
  ring

#print axioms rough_three
end Helmholtz.Simple.Upper.Defect.Shell.Orders
end
