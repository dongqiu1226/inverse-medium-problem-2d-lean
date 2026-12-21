import GeArcOriginal

/-!
Lemma 5.6, lines 1760–1768. Classification C.
All scalar Jacobi solutions in the Wronskian share a single curvature
profile and arclength parameter. The orientation is kept explicit.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def JacobiOn (K f f' : Scalar) (T : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) T, HasDerivAt f (f' t) t ∧ HasDerivAt f' (-K t*f t) t

def wronskian (f f' g g' : Scalar) (x : ℝ) := f x*g' x - f' x*g x

variable {T s t : ℝ} {K f f' g g' j j' c c' : Scalar}

theorem JacobiOn.derivative (hf : JacobiOn K f f' T) (hg : JacobiOn K g g' T)
    (hs : s ∈ Icc (0:ℝ) T) : HasDerivAt (wronskian f f' g g') 0 s := by
  have h₁ := (hf s hs).1.mul (hg s hs).2
  have h₂ := (hf s hs).2.mul (hg s hs).1
  unfold wronskian
  convert! h₁.sub h₂ using 1
  ring

theorem JacobiOn.preserve (hf : JacobiOn K f f' T) (hg : JacobiOn K g g' T)
    (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) :
    wronskian f f' g g' s = wronskian f f' g g' t := by
  let w := wronskian f f' g g'
  have hz (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) : w u = w 0 := by
    rcases hu.1.eq_or_lt with he|he
    · rw [he]
    have hd (v : ℝ) (hv : v ∈ Icc (0:ℝ) u) : HasDerivAt w 0 v :=
      hf.derivative hg (Icc_subset_Icc le_rfl hu.2 hv)
    obtain ⟨x,hx,hh⟩ := exists_deriv_eq_slope w he
      (fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv ↦ (hd v (Ioo_subset_Icc_self hv)).differentiableAt.differentiableWithinAt)
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv,sub_zero] at hh
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh.symm).resolve_right he.ne')
  exact (hz _ hs).trans (hz _ ht).symm

def BasisPair (K c c' j j' : Scalar) (T : ℝ) :=
  JacobiOn K c c' T ∧ JacobiOn K j j' T ∧
  c 0 = 1 ∧ c' 0 = 0 ∧ j 0 = 0 ∧ j' 0 = 1

theorem BasisPair.determinant (h : BasisPair K c c' j j' T)
    (ht : t ∈ Icc (0:ℝ) T) : c t*j' t - c' t*j t = 1 := by
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have hh := h.1.preserve h.2.1 ht hz
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := h
  simpa only [wronskian,h₁,h₂,h₃,h₄,one_mul,zero_mul,sub_zero] using hh

theorem BasisPair.translated (h : BasisPair K c c' j j' T)
    (hf : JacobiOn K f f' T) (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hz : f s = 0) (hd : f' s = 1) :
    f t = c s*j t - j s*c t := by
  have hc := h.1.preserve hf ht hs
  have hj := h.2.1.preserve hf ht hs
  have hh := h.determinant ht
  simp only [wronskian,hz,hd,mul_one,mul_zero,sub_zero] at hc hj
  linear_combination j t * hc - c t * hj - f t * hh

#print axioms JacobiOn.derivative
#print axioms JacobiOn.preserve
#print axioms BasisPair.determinant
#print axioms BasisPair.translated
end Helmholtz.Simple.FiniteMorse.RealArc
end
