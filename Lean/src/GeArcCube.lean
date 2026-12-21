import GeArcJets

/-!
Lemma 5.6, lines 1803 and 1832. Classification C.
Compactness is applied to a finite-dimensional set of polynomial
coefficients only. The constant is chosen before all input amplitudes,
scales and frequencies.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def InBox (a u v M : ℝ) := |a| ≤ M ∧ |u| ≤ M ∧ |v| ≤ M

def JetBound (b M C : ℝ) :=
  ∀ a u v, InBox a u v M → ∀ x ∈ sym b,
    let p := jet b a u v
    |p.g x| ≤ C ∧ |p.h x| ≤ C ∧ |p.hd x| ≤ C ∧ |p.r x| ≤ C ∧ |p.w x| ≤ C

variable {b M C a u v ρ : ℝ}

theorem jet_bound (b M : ℝ) : ∃ C : ℝ, 0 < C ∧ JetBound b M C := by
  let T := sym M ×ˢ (sym M ×ˢ (sym M ×ˢ sym b))
  have ht : IsCompact T := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let F := fun y : ℝ × ℝ × ℝ × ℝ ↦
    let p := jet b y.1 y.2.1 y.2.2.1
    let x := y.2.2.2
    |p.g x| + |p.h x| + |p.hd x| + |p.r x| + |p.w x|
  have hf : Continuous F := by
    simp only [F,jet,Sextic.g,Sextic.h,Sextic.hd,Sextic.r,Sextic.w]
    fun_prop
  obtain ⟨C,hc⟩ := ht.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro a u v ha x hx
  have hh : (a,u,v,x) ∈ T :=
    ⟨abs_le.mp ha.1,abs_le.mp ha.2.1,abs_le.mp ha.2.2,hx⟩
  have hu := (le_abs_self _).trans ((show |F (a,u,v,x)| ≤ C by
    simpa only [Real.norm_eq_abs] using hc _ hh).trans (le_max_right (1:ℝ) C))
  simp only [F] at hu
  let p := jet b a u v
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [hu,abs_nonneg (p.g x),abs_nonneg (p.h x),abs_nonneg (p.hd x),
      abs_nonneg (p.r x),abs_nonneg (p.w x)]

theorem bounded_rise {f g : Scalar} {x : ℝ} (hf : ∀ y, HasDerivAt f (g y) y)
    (hx : x ∈ sym b) (hb : 0 ≤ b) (hc : ∀ y ∈ sym b, |g y| ≤ C) :
    |f x - f 0| ≤ C*|x| := by
  have h (t : ℝ) (ht : t ∈ sym b) (u : ℝ) (hu : u ∈ sym b) (hs : t < u) :
      |f u - f t| ≤ C*|u-t| := by
    obtain ⟨w,hw,he⟩ := exists_deriv_eq_slope f hs
      (fun v _ ↦ (hf v).continuousAt.continuousWithinAt)
      (fun v _ ↦ (hf v).differentiableAt.differentiableWithinAt)
    rw [(hf w).deriv] at he
    rw [← (eq_div_iff (sub_ne_zero.mpr hs.ne')).mp he,abs_mul]
    exact mul_le_mul_of_nonneg_right (hc w
      ⟨ht.1.trans hw.1.le,hw.2.le.trans hu.2⟩) (abs_nonneg _)
  have hzero : (0:ℝ) ∈ sym b := ⟨neg_nonpos.mpr hb,hb⟩
  rcases lt_trichotomy x 0 with hs|hs|hs
  · simpa only [abs_sub_comm (f x) (f 0),zero_sub,abs_neg] using h x hx 0 hzero hs
  · simp [hs]
  · simpa only [sub_zero] using h 0 hzero x hx hs

theorem JetBound.lipschitz (hc : JetBound b M C) (ha : InBox a u v M) (hb : 0 < b)
    {x : ℝ} (hx : x ∈ sym b) :
    |(cap hb a u v).h x - v| ≤ C*|x| := by
  have h := bounded_rise (jet b a u v).deriv_h hx hb.le
    (fun y hy ↦ (hc _ _ _ ha y hy).2.2.1)
  rw [(jet_center b a u v).2.2] at h
  exact h

theorem JetBound.small (hc : JetBound b M C) (hb : 0 < b) (hr : 0 < ρ)
    (ha : InBox a u v (M*ρ)) {x : ℝ} (hx : x ∈ sym b) :
    |(cap hb a u v).g x| ≤ C*ρ := by
  have hh : InBox (a/ρ) (u/ρ) (v/ρ) M := by
    simp only [InBox,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact ha
  have h := congrFun (jet_scale b (a/ρ) (u/ρ) (v/ρ) ρ) x
  simp only [show ρ*(a/ρ) = a by field_simp,show ρ*(u/ρ) = u by field_simp,
    show ρ*(v/ρ) = v by field_simp] at h
  change |(jet b a u v).g x| ≤ C*ρ
  rw [h,abs_mul,abs_of_pos hr,mul_comm]
  exact mul_le_mul_of_nonneg_right (hc _ _ _ hh x hx).1 hr.le

#print axioms jet_bound
#print axioms bounded_rise
#print axioms JetBound.lipschitz
#print axioms JetBound.small
end Helmholtz.Simple.FiniteMorse.RealArc
end
