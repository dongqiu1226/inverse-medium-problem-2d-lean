import Helmholtz.P1S4Parts
import Helmholtz.P1S4Momentum
import Helmholtz.ShortSymbol

/-! Lemma 4.4, C. Uniformity of arbitrary-order nonstationary
phase on compact parameter windows for the normalized quadratic
phase. The recurrence never differentiates the medium in x. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.ShortSymbol
open scoped ContDiff
namespace Helmholtz.P1S4Phase

abbrev Parameters := (Plane × ℝ) × (Plane × ℝ)

def data (b : Symbol) (χ : ℝ → ℝ) (p : Parameters) (ξ : Plane) : ℂ :=
  ↑(b p.2.1 ξ * χ (‖ξ‖^2 * p.2.2))

def coeff (a : ℝ) (p : Parameters) (i : Fin 2) (ξ : Plane) :=
  coefficient a (velocity p.1.1 p.1.2 ξ) i

def iterate (a : ℝ) (b : Symbol) (χ : ℝ → ℝ) : ℕ → Parameters → Plane → ℂ
  | 0 => data b χ
  | j+1 => fun p => step (coeff a p) (iterate a b χ j p)

theorem coeff_smooth {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    ContDiff ℝ ∞ (fun q : Parameters × Plane => coeff a q.1 i q.2) := by
  have hv : ContDiff ℝ ∞ (fun q : Parameters × Plane => velocity q.1.1.1 q.1.1.2 q.2) := by
    unfold velocity
    fun_prop
  have hr := (recip_smooth ha).comp (hv.norm_sq ℝ)
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (hr.mul (hv.inner ℝ contDiff_const)))

theorem iterate_smooth {a : ℝ} {b : Symbol} {χ : ℝ → ℝ}
    (ha : 0 < a) (hb : ContDiff ℝ ∞ (Function.uncurry b)) (hχ : ContDiff ℝ ∞ χ) (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (iterate a b χ j)) := by
  induction j with
  | zero =>
    have hb' : ContDiff ℝ ∞ (fun q : Parameters × Plane => b q.1.2.1 q.2) :=
      hb.comp (show ContDiff ℝ ∞ (fun q : Parameters × Plane => (q.1.2.1,q.2)) by fun_prop)
    have hh : ContDiff ℝ ∞ (fun q : Parameters × Plane => ‖q.2‖^2 * q.1.2.2) :=
      (contDiff_snd.norm_sq ℝ).mul (by fun_prop)
    exact Complex.ofRealCLM.contDiff.comp (hb'.mul (hχ.comp hh))
  | succ j ih =>
    let F := fun i (q : Parameters × Plane) => (iterate a b χ j q.1 * coeff a q.1 i) q.2
    have hf (i) : ContDiff ℝ ∞ (F i) := ih.mul (coeff_smooth ha i)
    have hd (i) : ContDiff ℝ ∞ (fun q : Parameters × Plane =>
        fderiv ℝ (iterate a b χ j q.1 * coeff a q.1 i) q.2 (basis i)) := by
      rw [contDiff_iff_contDiffAt]
      intro p
      exact (P1S4Momentum.first ((hf i).contDiffAt (x := p))).clm_apply contDiffAt_const
    exact (ContDiff.sum (fun i _ => hd i)).neg

theorem inherited (a : ℝ) (b : Symbol) (χ : ℝ → ℝ) (j : ℕ) (p : Parameters) :
    tsupport (iterate a b χ j p) ⊆ tsupport (data b χ p) := by
  induction j with
  | zero => exact Subset.refl _
  | succ j ih => exact (step_support _ _).trans ih

theorem repeated {a : ℝ} {b : Symbol} {χ : ℝ → ℝ}
    (ha : 0 < a) (hb : ContDiff ℝ ∞ (Function.uncurry b)) (hχ : ContDiff ℝ ∞ χ)
    (p : Parameters) (hk : HasCompactSupport (data b χ p)) (L : ℝ)
    (hv : ∀ ξ, data b χ p ξ ≠ 0 → a ≤ ‖velocity p.1.1 p.1.2 ξ‖^2) (j : ℕ) :
    (L:ℂ)^j * (∫ ξ, data b χ p ξ * exponential p.1.1 p.1.2 L ξ) =
      ∫ ξ, iterate a b χ j p ξ * exponential p.1.1 p.1.2 L ξ := by
  have hs : tsupport (data b χ p) ⊆ {ξ | a ≤ ‖velocity p.1.1 p.1.2 ξ‖^2} :=
    closure_minimal (fun ξ hξ => hv ξ hξ)
      (isClosed_le continuous_const (by unfold velocity; fun_prop))
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    rw [pow_succ',mul_assoc,ih]
    have hdiff : ContDiff ℝ ∞ (iterate a b χ j p) :=
      (iterate_smooth ha hb hχ j).comp
        (show ContDiff ℝ ∞ (fun ξ : Plane => (p,ξ)) by fun_prop)
    have hc (i) : ContDiff ℝ ∞ (coeff a p i) := by
      have haux := (coeff_smooth ha i).comp
        (show ContDiff ℝ ∞ (fun ξ : Plane => (p,ξ)) by fun_prop)
      simpa only [Function.comp_def] using haux
    have hcpt : HasCompactSupport (iterate a b χ j p) :=
      hk.of_isClosed_subset (isClosed_tsupport _) (inherited _ _ _ _ _)
    exact parts hcpt hdiff (exponential_smooth p.1.1 p.1.2 L) hc (fun ξ hξ =>
      phase_identity ha p.1.1 p.1.2 L ξ (hs (inherited a b χ j p hξ)))

#print axioms coeff_smooth
#print axioms iterate_smooth
#print axioms inherited
#print axioms repeated
end Helmholtz.P1S4Phase
end
