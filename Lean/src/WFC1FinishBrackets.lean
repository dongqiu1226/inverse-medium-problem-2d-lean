import WFC1FinishWords

/-! Convert the coordinate equation into the all-order vanishing used
by the global symbol argument. The two orientations of the symplectic
contraction and the order of the symbols are treated independently. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open RigidStrip

variable {M : Model ℂ} {q : Slice ℂ} {x : Phase ℂ}

def whichAxis (i : Fin 2) : Bool := decide (i = 1)

theorem axes_real (i : Fin 2) : axes i = unitVec (whichAxis i) := by
  have h : east = 1 := by
    apply ext_inner_right ℝ
    intro z
    rw [east_eq]
    simp [Complex.inner]
  fin_cases i <;> simp [whichAxis,unitVec,axes,h]

theorem derivative_word {f : Phase ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (x d : Phase ℂ) :
    word [d] f x = deriv (fun t : ℝ => f (x + t • d)) 0 := by
  have he : HasDerivAt (fun t : ℝ => x+t • d) d 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hd := ((hf.differentiable (by simp) (x+(0:ℝ) • d)).hasFDerivAt.comp_hasDerivAt (0:ℝ) he).deriv
  simpa only [word,Function.comp_def,zero_smul,add_zero] using hd.symm

theorem base_word (hq : ContDiff ℝ ∞ q) (i : Fin 2) :
    word [tangentDir false i] (q ∘ project) x =
      partials (fun z => q (z,mom x)) [whichAxis i] (pos x) := by
  have h : ContDiff ℝ ∞ (q ∘ project) := hq.comp (project : Phase ℂ →L[ℝ] ℂ × ℂ).contDiff
  rw [derivative_word h]
  simp only [partials]
  congr 1
  funext t
  change q (pos x + t • axes i,mom x + t • (0:ℂ)) = _
  rw [axes_real,smul_zero,add_zero]

theorem fiber_word (hq : ContDiff ℝ ∞ q) (i : Fin 2) :
    word [tangentDir true i] (q ∘ project) x =
      partials (fun ξ => q (pos x,ξ)) [whichAxis i] (mom x) := by
  have h : ContDiff ℝ ∞ (q ∘ project) := hq.comp (project : Phase ℂ →L[ℝ] ℂ × ℂ).contDiff
  rw [derivative_word h]
  simp only [partials]
  congr 1
  funext t
  change q (pos x + t • (0:ℂ),mom x + t • axes i) = _
  rw [axes_real,smul_zero,add_zero]

theorem principal_regular (M : Model ℂ) : ContDiff ℝ ∞ (principal M) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℂ × ℂ → ℂ))).sub
    (contDiff_const.add (M.sr.comp contDiff_fst))

theorem potential_word (i : Fin 2) :
    word [tangentDir false i] (principal M ∘ project) x =
      -partials M.r [whichAxis i] (pos x) := by
  rw [base_word (principal_regular M)]
  simp only [partials]
  have he : HasDerivAt (fun t : ℝ => pos x+t • unitVec (whichAxis i))
      (unitVec (whichAxis i)) 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0:ℝ)).smul_const (unitVec (whichAxis i))).const_add (pos x)
  have h : HasDerivAt (fun t : ℝ => M.r (pos x+t • unitVec (whichAxis i)))
      (fderiv ℝ M.r (pos x + (0:ℝ) • unitVec (whichAxis i)) (unitVec (whichAxis i))) 0 :=
    (M.sr.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) he
  have h' := ((h.const_add 1).const_sub (‖mom x‖^2)).deriv
  unfold principal
  rw [h.deriv]
  exact h'

theorem split_brackets (hq : ContDiff ℝ ∞ q)
    (h : ∀ᶠ y in 𝓝 (project x), ZeroBrackets M q y) :
    SplitAxes x (principal M ∘ project) (q ∘ project) := by
  intro s i
  unfold SplitGerm
  filter_upwards [(project (E:=ℂ)).continuous.continuousAt.eventually h] with y hy
  cases s with
  | true =>
    right
    change word [tangentDir false i] (q ∘ project) y = 0
    rw [base_word hq]
    exact hy.1 _
  | false =>
    change word [tangentDir false i] (principal M ∘ project) y = 0 ∨
      word [tangentDir true i] (q ∘ project) y = 0
    rw [potential_word,fiber_word hq,neg_eq_zero]
    exact mul_eq_zero.mp (hy.2 [whichAxis i] (by simp))

theorem vanishing_of_brackets {z : ℂ × ℂ} (hq : ContDiff ℝ ∞ q)
    (h : ∀ᶠ y in 𝓝 z, ZeroBrackets M q y) : Vanishing M q z := by
  have hp : ContDiff ℝ ∞ (principal M ∘ project) := (principal_regular M).comp (project : Phase ℂ →L[ℝ] ℂ × ℂ).contDiff
  have hq' : ContDiff ℝ ∞ (q ∘ project) := hq.comp (project : Phase ℂ →L[ℝ] ℂ × ℂ).contDiff
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have hh := split_brackets (x:=pin 0 y) hq (M:=M) hy
  intro n hn
  rw [sliceWeyl,sliceWeyl,hh.zero hp hq' hn,hh.flip.zero hq' hp hn]

#print axioms vanishing_of_brackets
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
