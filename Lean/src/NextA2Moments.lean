import NextA2Template

/-! The first spatial derivative of a coefficient-dependent symbol
is needed only through a Lipschitz estimate. Perform all momentum
integrations by parts before inserting the smoothed media. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open Helmholtz.Nontrapping.EscapeGraph
open scoped Real Topology ContDiff

theorem weighted_moment (n : ℕ) {r : ℝ} {u v : ℂ}
    (hr : 0 ≤ r) (he : r ≤ ‖v‖) :
    r^(n+1)*‖u‖ ≤ r^n*‖-v*u‖ := by
  rw [pow_succ,mul_assoc,norm_mul,norm_neg]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (pow_nonneg hr _)

namespace Template
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V × Plane → ℂ}

theorem moments (h : Template F) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ (∀ u z, ‖z‖^n*‖inv F u z‖ ≤ C) ∧
      ∀ u v z, ‖z‖^n*‖inv F u z - inv F v z‖ ≤ C*‖u-v‖ := by
  classical
  induction n generalizing F with
  | zero => simpa only [pow_zero,one_mul] using h.zeroth
  | succ n ih =>
    obtain ⟨s,hs⟩ := test_directions
    choose C hc h₁ h₂ using fun e => ih (h.momentum e)
    have hp : 0 ≤ ∑ e ∈ s, C e := Finset.sum_nonneg fun e _ => (hc e).le
    have he (e) (he : e ∈ s) : C e ≤ (∑ d ∈ s, C d)+1 :=
      (Finset.single_le_sum (f:=C) (fun d _ => (hc d).le) he).trans
        (le_add_of_nonneg_right zero_le_one)
    refine ⟨_,show 0 < (∑ e ∈ s, C e)+1 by positivity,?_,?_⟩
    · intro u z
      by_cases hz : z = 0
      · rw [hz,norm_zero,zero_pow (Nat.succ_ne_zero n),zero_mul];positivity
      obtain ⟨e,hs',hh⟩ := hs z hz
      refine (weighted_moment n (norm_nonneg z) hh).trans ?_
      rw [← h.inv_derivative]
      exact (h₁ e u z).trans (he e hs')
    intro u v z
    by_cases hz : z = 0
    · rw [hz,norm_zero,zero_pow (Nat.succ_ne_zero n),zero_mul];positivity
    obtain ⟨e,hs',hh⟩ := hs z hz
    refine (weighted_moment n (norm_nonneg z) hh).trans ?_
    rw [mul_sub,← h.inv_derivative,← h.inv_derivative]
    exact (h₂ e u v z).trans (mul_le_mul_of_nonneg_right (he e hs') (norm_nonneg _))

/-- A single global rescaling by 2π converts from the angular
frequency convention of the article to cycles per unit length. -/
def cycles (F : V × Plane → ℂ) (p : V × Plane) := F (p.1,scaled 1 p.2)

theorem scaled_template (h : Template F) : Template (cycles F) := by
  have hs : ContDiff ℝ ∞ (scaled 1) := by unfold scaled; fun_prop
  refine ⟨h.smooth.comp (contDiff_fst.prodMk (hs.comp contDiff_snd)),?_⟩
  let g := fun p : V × Plane => (p.1,(2*π*1)⁻¹ • p.2)
  have hg : Continuous g := continuous_fst.prodMk ((continuous_const (y := (2*Real.pi*1)⁻¹)).smul continuous_snd)
  apply HasCompactSupport.intro (h.compact.isCompact.image hg)
  rintro ⟨u,p⟩ hp
  by_contra hn
  refine hp ⟨(u,scaled 1 p),subset_tsupport F hn,?_⟩
  simp only [g,scaled,inv_smul_smul₀ (by positivity : (2*π*1:ℝ) ≠ 0)]

theorem cycle_cont (h : Template F) :
    Continuous (fun p : V × Plane => planeProfile (fiber F p.1) p.2) :=
  h.scaled_template.joint

end Template

def tail4 (r : ℝ) := radialTail r/(1+r)
theorem tail4_pos {r : ℝ} (hr : 0 ≤ r) : 0 < tail4 r := by
  unfold tail4 radialTail
  positivity

theorem tail4_le {r : ℝ} (hr : 0 ≤ r) : tail4 r ≤ radialTail r := by
  have h : 0 ≤ radialTail r := by unfold radialTail; positivity
  exact div_le_self h (le_add_of_nonneg_right hr)

theorem first_tail4 {r : ℝ} (hr : 0 ≤ r) : r*tail4 r ≤ radialTail r := by
  have h : 0 ≤ radialTail r := by unfold radialTail; positivity
  rw [tail4,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem fourth_bound {r a b c : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hb : a ≤ b) (hc : r^4*a ≤ c) : a ≤ 16*(b+c)*tail4 r := by
  have hb' := ha.trans hb
  have hc' := (mul_nonneg (pow_nonneg hr 4) ha).trans hc
  have he : tail4 r = 1/(1+r)^4 := by
    unfold tail4 radialTail
    field_simp <;> ring
  rw [he]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rcases le_total r 1 with h | h
  · have h₁ := pow_le_pow_left₀ (show 0 ≤ 1+r by positivity) (by linarith : 1+r ≤ 2) 4
    exact (mul_le_mul_of_nonneg_left h₁ ha).trans (by linarith)
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 1+r by positivity) (by linarith : 1+r ≤ 2*r) 4
  calc
    _ ≤ a*(2*r)^4 := mul_le_mul_of_nonneg_left h₁ ha
    _ = 16*(r^4*a) := by ring
    _ ≤ _ := by linarith

namespace Template
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V × Plane → ℂ}

theorem fourth (h : Template F) :
    ∃ C : ℝ, 0 < C ∧
      (∀ u z, ‖planeProfile (fiber F u) z‖ ≤ C*tail4 ‖z‖) ∧
      ∀ u v z, ‖planeProfile (fiber F u) z - planeProfile (fiber F v) z‖ ≤
        ‖u-v‖*(C*tail4 ‖z‖) := by
  obtain ⟨B,hb,h₀,h₁⟩ := h.scaled_template.zeroth
  obtain ⟨C,hc,h₂,h₃⟩ := h.scaled_template.moments 4
  refine ⟨16*(B+C),by positivity,?_,?_⟩
  · intro u z
    exact fourth_bound (norm_nonneg _) (norm_nonneg _) (h₀ u z) (h₂ u z)
  intro u v z
  exact (fourth_bound (norm_nonneg _) (norm_nonneg _) (h₁ u v z) (h₃ u v z)).trans_eq
    (by ring)

/-- Constants in the arbitrary power estimate do not depend on the
sampled coefficient values or on the base point. -/
theorem rapid (h : Template F) (P : ℝ) (hp : 0 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ u z,
      ‖z‖^P * ‖planeProfile (fiber F u) z‖ ≤ C * radialTail ‖z‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (P+3)
  obtain ⟨A,ha,h₀,_⟩ := h.scaled_template.zeroth
  obtain ⟨B,hb,h₁,_⟩ := h.scaled_template.moments n
  refine ⟨8*(A+B),by positivity,?_⟩
  intro u z
  change ‖z‖^P * ‖inv (cycles F) u z‖ ≤ _
  unfold radialTail
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rcases le_total ‖z‖ 1 with hz | hz
  · have hpow := Real.rpow_le_rpow (norm_nonneg z) hz hp.le
    rw [Real.one_rpow] at hpow
    have ht : (1+‖z‖)^3 ≤ (2:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    exact (mul_le_mul (mul_le_mul hpow (h₀ u z) (norm_nonneg _) zero_le_one)
      ht (by positivity) (by positivity)).trans (by linarith)
  have hpos := zero_lt_one.trans_le hz
  have hpow := Real.rpow_le_rpow_of_exponent_le hz hn.le
  rw [Real.rpow_natCast,Real.rpow_add hpos,Real.rpow_ofNat] at hpow
  have ht : (1+‖z‖)^3 ≤ (2*‖z‖)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ ‖z‖^P * ‖inv (cycles F) u z‖ * (2*‖z‖)^3 :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 8*((‖z‖^P * ‖z‖^3)*‖inv (cycles F) u z‖) := by ring
    _ ≤ 8*(‖z‖^n*‖inv (cycles F) u z‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((h₁ u z).trans
      (le_add_of_nonneg_left ha.le)) (by norm_num)

end Template
end Helmholtz.Nontrapping.ShellGain.Arc
end
