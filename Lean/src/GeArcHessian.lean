import GeArcWronskian

/-!
Lemma 5.6, lines 1760–1769. Classification C.
The transverse variation is a Jacobi field with boundary data (1,0)
at the two ends. Its derivative at entry is derived by the Wronskian.
The common boundary-curvature term cancels for the two distances.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {K c c' j j' f f' g g' h h' : Scalar} {T s t ρ μ : ℝ}

theorem BasisPair.fan (hb : BasisPair K c c' j j' T) (hf : JacobiOn K f f' T)
    (ht : t ∈ Icc (0:ℝ) T) : f t = f 0*c t + f' 0*j t := by
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have hc := hb.1.preserve hf ht hz
  have hj := hb.2.1.preserve hf ht hz
  have hh := hb.determinant ht
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := hb
  simp only [wronskian,h₁,h₂,h₃,h₄] at hc hj
  linear_combination j t * hc - c t * hj - f t * hh

theorem BasisPair.entry (hb : BasisPair K c c' j j' T) (hf : JacobiOn K f f' T)
    (ht : t ∈ Icc (0:ℝ) T) (hf₀ : f 0 = 1) (hft : f t = 0) (hj : 0 < j t) :
    -f' 0 = c t / j t := by
  have hh := hb.fan hf ht
  rw [hf₀,hft,one_mul] at hh
  exact (eq_div_iff hj.ne').mpr (by linarith)

theorem BasisPair.hessian (hb : BasisPair K c c' j j' T)
    (hf : JacobiOn K f f' T) (hg : JacobiOn K g g' T) (hh : JacobiOn K h h' T)
    (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hf₀ : f 0 = 1) (hfs : f s = 0) (hg₀ : g 0 = 1) (hgt : g t = 0)
    (hhs : h s = 0) (hh' : h' s = 1) (hjs : 0 < j s) (hjt : 0 < j t)
    (μ curvature : ℝ) :
    (curvature - μ^2*f' 0) - (curvature - μ^2*g' 0) =
      μ^2 * h t / (j s*j t) := by
  have h₁ := hb.entry hf hs hf₀ hfs hjs
  have h₂ := hb.entry hg ht hg₀ hgt hjt
  have h₃ := hb.translated hh hs ht hhs hh'
  calc
    _ = μ^2*(-f' 0 - (-g' 0)) := by ring
    _ = _ := by
      rw [h₁,h₂,h₃]
      field_simp
      <;> ring

theorem normalized_abs {D H Js Jt : ℝ} (hr : 0 < ρ) (hs : 0 < Js) (ht : 0 < Jt)
    (he : D = μ^2*H/(Js*Jt)) :
    |D/ρ| = μ^2*|H|/(ρ*Js*Jt) := by
  rw [he,abs_div,abs_div,abs_mul,abs_of_nonneg (sq_nonneg μ),
    abs_of_pos (mul_pos hs ht),abs_of_pos hr]
  ring

theorem hessian_lower {a A J Js Jt : ℝ}
    (ha : 0 < a) (hr : 0 < ρ) (hs : 0 < Js) (ht : 0 < Jt)
    (hc : a ≤ μ) (hJ : a*ρ ≤ J) (h₁ : Js ≤ A) (h₂ : Jt ≤ A) :
    a^3/A^2 ≤ μ^2*J/(ρ*Js*Jt) := by
  have hA := hs.trans_le h₁
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ a^3*(ρ*A*A) := by gcongr
    _ = a^2*(a*ρ)*A^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ ha.le hc 2) hJ
        (mul_pos ha hr).le (sq_nonneg _)) (sq_nonneg _)

#print axioms BasisPair.fan
#print axioms BasisPair.entry
#print axioms BasisPair.hessian
#print axioms normalized_abs
#print axioms hessian_lower
end Helmholtz.Simple.FiniteMorse.RealArc
end
