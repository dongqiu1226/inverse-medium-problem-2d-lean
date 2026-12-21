import GeArcPush

/-!
Lemma 5.6, lines 1776–1786. Classification C.
The data are the translated sign-normalized phase and two derivatives
on the enlarged interval. The inverse is selected from chart_window.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

structure Morse (R α β : ℝ) where
  φ : Scalar
  v : Scalar
  h : Scalar
  critical : v 0 = 0
  dφ : ∀ t ∈ zone R, HasDerivAt φ (v t) t
  dv : ∀ t ∈ zone R, HasDerivAt v (h t) t
  continuous : ContinuousOn h (zone R)
  pinched : ∀ t ∈ zone R, α ≤ h t ∧ h t ≤ β

variable {R α β b t u x y : ℝ}

def Morse.inv (p : Morse R α β) (x : ℝ) :=
  Classical.epsilon (fun t ↦ t ∈ zone R ∧ chart p.h t = x)

def Morse.jac (p : Morse R α β) (x : ℝ) :=
  Real.sqrt (Q p.h (p.inv x)) / mean p.h (p.inv x)

def win (R α : ℝ) := zone (R*Real.sqrt α)

theorem window_open (R α : ℝ) : IsOpen (win R α) := isOpen_Ioo

theorem window_inside (hb : b < R*Real.sqrt α) : sym b ⊆ win R α :=
  fun _ hx ↦ ⟨(neg_lt_neg hb).trans_le hx.1,hx.2.trans_lt hb⟩

theorem Morse.unique (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    ∃! t : ℝ, t ∈ zone R ∧ chart p.h t = x :=
  chart_window p.critical p.dφ p.dv ha p.continuous p.pinched (abs_lt.mpr hx)

theorem Morse.at_inv (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    p.inv x ∈ zone R ∧ chart p.h (p.inv x) = x :=
  Classical.epsilon_spec (p.unique ha hx).exists

theorem Morse.origin (p : Morse R α β) (hR : 0 < R) (ha : 0 < α) :
    p.inv 0 = 0 := by
  have h : (0:ℝ) ∈ win R α := abs_lt.mp (by rw [abs_zero]; positivity)
  exact (p.unique ha h).unique (p.at_inv ha h)
    ⟨⟨neg_lt_zero.mpr hR,hR⟩,by simp [chart]⟩

theorem Morse.secant (p : Morse R α β) (ha : 0 < α)
    (ht : t ∈ zone R) (hu : u ∈ zone R) :
    α / Real.sqrt β * |u-t| ≤ |chart p.h u - chart p.h t| := by
  have hh (a : ℝ) (ha' : a ∈ zone R) (b : ℝ) (hb' : b ∈ zone R) (hlt : a < b) :
      α / Real.sqrt β * |b-a| ≤ |chart p.h b - chart p.h a| := by
    rw [abs_of_pos (sub_pos.mpr hlt)]
    exact (chart_secant p.critical p.dφ p.dv ha p.continuous p.pinched ha' hb' hlt).1.trans
      (le_abs_self _)
  rcases lt_trichotomy t u with h|h|h
  · exact hh t ht u hu h
  · simp [h]
  · rw [abs_sub_comm u t,abs_sub_comm (chart p.h u) (chart p.h t)]
    exact hh u hu t ht h

theorem Morse.separation (p : Morse R α β) (ha : 0 < α)
    (hx : x ∈ win R α) (hy : y ∈ win R α) :
    α / Real.sqrt β * |p.inv y - p.inv x| ≤ |y-x| := by
  have h₁ := p.at_inv ha hx
  have h₂ := p.at_inv ha hy
  simpa only [h₁.2,h₂.2] using p.secant ha h₁.1 h₂.1

theorem Morse.phase (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    p.φ (p.inv x) = p.φ 0 + x^2/2 := by
  have h := p.at_inv ha hx
  simpa only [h.2] using
    normal_form p.critical p.dφ p.dv ha p.continuous p.pinched _ h.1

#print axioms window_open
#print axioms window_inside
#print axioms Morse.unique
#print axioms Morse.at_inv
#print axioms Morse.origin
#print axioms Morse.secant
#print axioms Morse.separation
#print axioms Morse.phase
end Helmholtz.Simple.FiniteMorse.RealArc
end
