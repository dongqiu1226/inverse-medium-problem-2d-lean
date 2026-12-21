import CnHessianSize

/-!
Appendix A, lines 2660–2667 and 2680. Compactly supported Sobolev smooth composition and strict subcritical Hölder embedding are separate literature inputs. The composition is applied only on its domain of smoothness.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

open Coarse

def logWeight (m : Fn) : Fn := fun p ↦ Real.log (m p)/2
def contrast (m : Fn) : Fn := fun p ↦ m p-1
def Quarter (w : Fn) (L : ℝ) : Prop :=
  ∀ x y : Plane, ∀ r : ℝ, 0 ≤ r → ‖x-y‖ ≤ r^4 →
    |w x-w y| ≤ L*r ∧ ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ L*r

def Embedding : Prop :=
  ∀ (f : Fn) (M : ℝ), Continuous f → HasCompactSupport f → Hfive f M →
    ContDiff ℝ 1 f ∧ ∃ L : ℝ, 0 < L ∧ Quarter f L

def Composition : Prop :=
  ∀ (f : Fn) (M : ℝ), Continuous f → HasCompactSupport f → Hfive f M →
    ∀ (J : Set ℝ), IsOpen J → (∀ p, f p ∈ J) →
    ∀ (g : ℝ → ℝ), ContDiffOn ℝ ∞ g J → g 0 = 0 → ∃ N : ℝ, Hfive (g ∘ f) N

def SmoothDerivative : Prop :=
  ∀ (f ρ : Fn), ContDiff ℝ 1 f → HasCompactSupport f → test ρ →
    ∀ ε : ℝ, 0 < ε → ∀ x v : Plane, route v (smooth ρ f ε) x =
      ∫ z : Plane, ρ z * route v f (x-ε • z)

variable {m f : Fn} {M C R : ℝ}

theorem compact_zero (hf : ∀ p : Plane, R < ‖p‖ → f p = 0) :
    HasCompactSupport f := by
  have he : Function.support f ⊆ Metric.closedBall (0:Plane) R := by
    intro p hp
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h ↦ hp (hf p h))
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport f)
    (closure_minimal he Metric.isClosed_closedBall)

theorem compact_contrast (hf : flatOutside m R) : HasCompactSupport (contrast m) :=
  compact_zero (R := R) (fun p hp ↦ by rw [contrast,hf p hp,sub_self])

theorem compact_log (hf : flatOutside m R) : HasCompactSupport (logWeight m) :=
  compact_zero (R := R) (fun p hp ↦ by simp [logWeight,hf p hp])

theorem log_cont (hm : Continuous m) (hp : ∀ p, 0 < m p) : Continuous (logWeight m) :=
  (hm.log (fun p ↦ (hp p).ne')).div_const 2

theorem sobolev_log (hE : Embedding) (hC : Composition) (hm : Continuous m)
    (hp : ∀ p, 0 < m p) (hf : flatOutside m R) (h₅ : Hfive (contrast m) M) :
    ContDiff ℝ 1 m ∧ ContDiff ℝ 1 (logWeight m) ∧
      ∃ N L : ℝ, Hfive (logWeight m) N ∧ 0 < L ∧ Quarter (logWeight m) L := by
  have ht : Continuous (contrast m) := hm.sub continuous_const
  have hd := (hE _ _ ht (compact_contrast hf) h₅).1
  have hd' : ContDiff ℝ 1 m := by
    have he : m = fun x ↦ contrast m x+1 := funext (fun x ↦ by simp [contrast])
    rw [he]
    exact hd.add contDiff_const
  let g : ℝ → ℝ := fun u ↦ Real.log (1+u)/2
  have hg : ContDiffOn ℝ ∞ g (Ioi (-1)) := by
    apply ((contDiffOn_const.add contDiffOn_id).log ?_).div_const
    intro u hu
    have hu' : -1 < u := hu
    change 1 + u ≠ 0
    linarith
  have hJ (p : Plane) : contrast m p ∈ Ioi (-1) := by
    change -1 < m p-1
    linarith [hp p]
  obtain ⟨N,hN⟩ := hC _ _ ht (compact_contrast hf) h₅ _ isOpen_Ioi hJ g hg (by simp [g])
  have he : g ∘ contrast m = logWeight m :=
    funext fun p ↦ by simp [g,contrast,logWeight,add_comm]
  rw [he] at hN
  obtain ⟨h₁,L,hL,h₂⟩ := hE _ _ (log_cont hm hp) (compact_log hf) hN
  exact ⟨hd',h₁,N,L,hN,hL,h₂⟩

theorem force_log (hd : Differentiable ℝ m) (hp : ∀ p, 0 < m p) :
    force m = impulse (logWeight m) := by
  funext p
  ext i
  have hl : HasDerivAt (fun t : ℝ ↦ p + t • basis i) (basis i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (basis i)).const_add p
  have h₁ : HasDerivAt (fun t : ℝ ↦ m (p+t • basis i)) (fderiv ℝ m p (basis i)) 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero] using
      (hd (p+(0:ℝ) • basis i)).hasFDerivAt.comp_hasDerivAt 0 hl
  have h₂ := (h₁.log (by simpa using (hp p).ne')).div_const 2
  have hd' : Differentiable ℝ (logWeight m) :=
    by
      have hlog := Differentiable.log hd (fun p => (hp p).ne')
      unfold logWeight
      simpa only [div_eq_mul_inv] using hlog.mul_const (2 : ℝ)⁻¹
  have h₃ : HasDerivAt (fun t : ℝ ↦ logWeight m (p+t • basis i))
      (route (basis i) (logWeight m) p) 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero,route] using
      (hd' (p+(0:ℝ) • basis i)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he := h₃.unique h₂
  have hi : force m p i = (1/m p)*fderiv ℝ m p (basis i) := by
    rw [← proj_eval]
    exact force_inner m p (basis i)
  rw [hi,impulse_axis,he]
  simp only [zero_smul,add_zero,div_eq_mul_inv]
  ring

#print axioms compact_zero
#print axioms compact_contrast
#print axioms compact_log
#print axioms log_cont
#print axioms sobolev_log
#print axioms force_log

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
