import CnSynchronized

/-!
Appendix A, lines 2742–2747 and 2765 ff. Select constants before the smoothing scale and the individual smooth Lipschitz bound. The strip may end at any time strictly before extinction.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


def stripBudget (C ρ d A : ℝ) (N : ℕ) :=
  max 1 (max (2*(π*ρ)) (max (duration C ρ d) (2^N*(2*C^3)*A)))

def margin (C ρ d A r : ℝ) (N : ℕ) :=
  1/(anchorScale C ρ d * ceiling (stripBudget C ρ d A N) r)

variable {n m f : Fn} {E ρ d A r C D t : ℝ} {N : ℕ}
variable {P : ℝ → ℝ} {Y : Family} {S : Domains} {p : Plane}

theorem choose_depth (C ρ : ℝ) : ∃ N : ℕ, variationCap C ρ ≤ 2^N/2 := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (2*variationCap C ρ)
    (by norm_num : (1:ℝ) < 2)
  exact ⟨N,by linarith⟩

theorem anchor_ge (hc : 0 < C) (hρ : 0 < ρ) (hd : 0 < d) :
    ρ ≤ anchorScale C ρ d := by
  unfold anchorScale
  linarith [show 0 < 4*(C+1)*(π*ρ)/d by positivity]

theorem margin_pos (hc : 0 < C) (hρ : 0 < ρ) (hd : 0 < d) (A r : ℝ) (N : ℕ) :
    0 < margin C ρ d A r N :=
  div_pos zero_lt_one (mul_pos (hρ.trans_le (anchor_ge hc hρ hd)) (Real.exp_pos _))

theorem uniform_curvature {a k K : Scalar} (hμ : Mollified n A (r^3) f)
    (hlog : logWeight m = f) (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D)
    (hm : Bounds m C) (hf : flatOutside m ρ) (hρ : 0 < ρ)
    (h : Classical (Ico 0 E) Y) (g : ShorteningLaw m (Ico 0 E) Y P)
    (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ)
    (hS : ShrinkingCircle m ρ S p E P (coordinates P Y) (coordinates P (momentum m P Y)))
    (hg : Loss m ρ d) (hd : 0 < d) (hr : 1 ≤ r)
    (hN : variationCap C ρ ≤ 2^N/2) (ht : t ∈ Ioo 0 E)
    (ha : AngleStrip m ρ P (coordinates P Y) t a k K) (u : ℝ) :
    margin C ρ d A r N ≤ k t u := by
  have hi : Icc 0 t ⊆ Ico 0 E := fun _ h₁ ↦ ⟨h₁.1,h₁.2.trans_lt ht.2⟩
  have he := extra_from_motion hs hc h g hi ha
  have hv := anchor_ge hm.cp hρ hd
  have hw (s : ℝ) (hs' : s ∈ Icc 0 t) : 0 < width P s :=
    mul_pos (by norm_num) (g.positive _ (hi hs'))
  have h₀ : width P 0 ≤ stripBudget C ρ d A N := by
    unfold width stripBudget
    rw [hP]
    exact le_max_of_le_right (le_max_left _ _)
  have h₁ : t ≤ stripBudget C ρ d A N := by
    have hℓ := (regular_length hS hm hc hf hρ hg hd ht).1
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left hℓ))
  refine curvature_lower ha he hc hf hρ hw h₀ (le_max_left _ _) hr ht.1 h₁ hv
    (fun s hs' ↦ anchor hS hm hc hf hρ hg hd ha ht.2 (Ioo_subset_Icc_self hs')) ?_ u
  intro s hs'
  have hℓ := (regular_length hS hm hc hf hρ hg hd
    (show s ∈ Ioo 0 E from ⟨hs'.1,hs'.2.trans ht.2⟩)).2.2
  refine (measured_ambient hμ hlog hs hc hm hf hρ h g hi hY hP ha hN hs' hℓ).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) (by positivity)

theorem actual_margin (hμ : Mollified n A (r^3) f) (hlog : logWeight m = f)
    (hs : ContDiff ℝ ∞ m) (hc : Coefficient m D)
    (hm : Bounds m C) (hf : flatOutside m ρ) (hρ : 0 < ρ)
    (h : Classical (Ico 0 E) Y) (g : ShorteningLaw m (Ico 0 E) Y P)
    (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ)
    (hS : ShrinkingCircle m ρ S p E P (coordinates P Y) (coordinates P (momentum m P Y)))
    (hg : Loss m ρ d) (hd : 0 < d) (hr : 1 ≤ r)
    (hN : variationCap C ρ ≤ 2^N/2) (ht : t ∈ Ioo 0 E)
    {F V W : ℝ → Plane} (ha : Motion m ρ P (coordinates P Y)
      (coordinates P (momentum m P Y)) t F V W) (s : ℝ) :
    margin C ρ d A r N ^ 2 ≤ bend m (coordinates P Y t s) (F s) := by
  obtain ⟨a,k,K,hi⟩ := hS.regular _ ht
  have hp := ha.loop.period
  have hu : P t*(s/P t) = s := by field_simp
  obtain ⟨θ,hθ,_⟩ := hi.charts t ⟨ht.1,le_rfl⟩ (s/P t)
  have he := curvature_force ha hθ.here hc
  rw [hu] at he
  rw [he]
  exact pow_le_pow_left₀ (margin_pos hm.cp hρ hd _ _ _).le
    (uniform_curvature hμ hlog hs hc hm hf hρ h g hY hP hS hg hd hr hN ht hi _) _

#print axioms choose_depth
#print axioms anchor_ge
#print axioms margin_pos
#print axioms uniform_curvature
#print axioms actual_margin

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
