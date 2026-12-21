import HourBTransfer
import HourBThresholds
import HourLongBand

/-! main.tex 1917–2018. Join the two arguments with one H^{-1/2}
norm and one sequence of cutoff choices. OpticalData lists the remaining
physical, regularity and operator hypotheses, including in particular the
two realizations of the filtered backprojection. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.OpticalComparison
open scoped Real
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

structure Prior (a b : Medium) (m A : ℝ) : Prop where
  bound : energyError a b ≤ A
  weak : energyError a b^((11:ℝ)/10) ≤ A*weakError a b
  strong : uniformError a b ≤ A*energyError a b^((5:ℝ)/6)
  low : ∀ R : ℝ, 1 ≤ R →
    energyError a b ≤ A*(R^((1:ℝ)/2)*weakError a b + R^(-m))

def OpticalData (S : Set Medium) (F : Forward) (m : ℝ) : Prop :=
  ∃ (s : Survey) (o : Observation) (k₀ A : ℝ), 0 < A ∧
    s.Valid S ∧ o.Sound s S F m k₀ ∧
    ∀ a ∈ S, ∃ p : RayMaps s A, p.Estimates ∧ ∀ b ∈ S,
      Prior a b m A ∧ p.OnPair a b m ∧
      ∀ k : ℝ, 1 ≤ k → k₀ ≤ k → GreenBounds s o a b k (mismatch F a b k) A

theorem common_price (a b c d e f : ℝ) :
    ∃ x : ℝ, a ≤ x ∧ b ≤ x ∧ c ≤ x ∧ d ≤ x ∧ e ≤ x ∧ f ≤ x := by
  refine ⟨max a (max b (max c (max d (max e f)))),?_⟩
  simp [le_max_iff]

theorem geometric {S : Set Medium} {F : Forward} {m Z₀ : ℝ}
    (hm : 5 ≤ m) (hz : 0 ≤ Z₀) (hp : ∀ a ∈ S, ∀ b ∈ S, uniformError a b ≤ Z₀)
    (h : OpticalData S F m) : ∃ p : Parameters m, Diff.Geometric S F m p := by
  obtain ⟨s,o,k₀,A,hA,hS,hO,hpairs⟩ := h
  obtain ⟨J,hJ,hj⟩ := hS.rays.2.2.2
  obtain ⟨V,hV,hv⟩ := Survey.probes hS A
  let E := o.price s
  let T := transferCost A
  have he : 0 < E := o.positive s
  have ht : 0 ≤ T := transferCost_nn hA.le
  obtain ⟨C,h₁,h₂,h₃,h₄,h₅,h₆⟩ := common_price A (J*rayCost m E A)
    (A*(rayCost m E A+1)) (firstCost E * 6^((4:ℝ)/5)) (V*(T+1)) (maxCost A V T)
  have hC := hA.trans_le h₁
  obtain ⟨p,hs⟩ := choose_parameters (k₀:=k₀) hm hC he hz
  have ha := h₁.trans hs.price
  refine ⟨p,?_⟩
  intro a ha' b hb K hK k hk hd
  obtain ⟨hkk,hk₁,hr,hcut,hsmall⟩ := hs.frequency K hK k hk
  have hk₀ := zero_lt_one.trans_le hk₁
  have hr₀ := inv_pos.mpr hk₀
  have ht₀ := mismatch_nonneg F a b k
  have hx : 0 ≤ energyError a b := norm_nonneg _
  have hu : 0 ≤ uniformError a b := norm_nonneg _
  have hh := weak_nonneg a b
  obtain ⟨q,hq,hrest⟩ := hpairs a ha'
  obtain ⟨hpr,hi,hgreen⟩ := hrest b hb
  obtain ⟨hpre,hsp⟩ := Observation.split hO hm ha' hb hk₀ hkk
  refine ⟨weakError a b,hh,?_,?_⟩
  · intro hco
    exact coarse_input hA he hm hk₀ hco hJ (hj a ha' _ (contrast_supported a b))
      ha (h₂.trans hs.price) (h₃.trans hs.price) hpr.bound hpr.weak hsp hq hi
      (hs.threshold _ _ _ hr₀.le hco hd.le hx hpre)
  intro hfi
  have htr := sharp_transfer hS hA.le hk₁ ht₀ ha' (hgreen k hk₁ hkk)
  obtain ⟨hweak,hmax⟩ := fine_output hk₁ ht₀ hA.le hV.le ht hi.probe htr (hv a ha' b k hk₁)
  have hfc : 0 ≤ firstCost E := by unfold firstCost; positivity
  have hM : 0 ≤ maxCost A V T := by unfold maxCost; positivity
  have hc := p.hc
  refine ⟨hpr.weak.trans (mul_le_mul_of_nonneg_right ha hh),
    hpr.strong.trans (mul_le_mul_of_nonneg_right ha (by positivity)),
    (preliminary_fine hfc hm ht₀ hfi.le hr hpre).trans
      (mul_le_mul_of_nonneg_right (h₄.trans hs.price) (by positivity)),hsmall,
    hweak.trans (mul_le_mul_of_nonneg_right (h₅.trans hs.price) (by positivity)),
    ?_,hcut,hs.root,hs.finalScale,(hp a ha' b hb).trans hs.prior,?_⟩
  · intro u hu₀ hu₁
    have hl := hpr.low u⁻¹ ((one_le_inv₀ hu₀).mpr hu₁)
    rw [Real.inv_rpow hu₀.le,inv_mul_eq_div,Real.inv_rpow hu₀.le,
      Real.rpow_neg hu₀.le,inv_inv] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ha (by positivity))
  intro u hu₀ hu₁
  have htail := (mul_le_mul_of_nonneg_right h₆
    (by positivity : 0 ≤ 1+p.c^(-m))).trans hs.tail
  exact rescale_fine hc hs.smallC hu₀ hr₀ ht₀ hx hu hh hM (h₆.trans hs.price) htail
    (hmax (p.c/u) ((one_le_div hu₀).mpr hu₁))

#print axioms geometric
end Helmholtz.Simple.Upper
end
