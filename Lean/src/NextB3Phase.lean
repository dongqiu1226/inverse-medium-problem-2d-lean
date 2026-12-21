import NextB3Window

/-! Chain rule at a critical point, and derivative bookkeeping at
orders four and five. The change of parameter uses only C⁴ regularity. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary
open Helmholtz.Simple.FiniteMorse Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1000000

variable {L T H W M ρ σ t : ℝ} {f g : ℝ → ℝ} {U : ArcParam}
  {n : ℕ} {F : Optics} {q : PairX} {e : Bool}

def d2 (f : ℝ → ℝ) := deriv (deriv f)
def scaleBy (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) := σ*f x
def pullback (U : ArcParam) (f : ℝ → ℝ) (t x : ℝ) := f (U.t x+t)

theorem d2_iter (f : ℝ → ℝ) : d2 f = iteratedDeriv 2 f := by
  simp [d2,iteratedDeriv_succ]

theorem reduced_hess (F : Optics) (q : PairX) (e : Bool) :
    |d2 (reducedPhase F q) (F.endpoint q e)| = F.hess q e := by
  rw [d2_iter]; rfl

theorem scale_d (σ : ℝ) (hf : Differentiable ℝ f) :
    deriv (scaleBy σ f) = scaleBy σ (deriv f) := by
  funext t
  exact ((hf t).hasDerivAt.const_mul σ).deriv

theorem ctrl_scale (σ : ℝ) (hf : Controlled n T f) :
    Controlled n (|σ| * T) (scaleBy σ f) := by
  induction n generalizing f with
  | zero =>
    rw [Controlled]
    refine ⟨continuous_const.mul hf.cont,fun x => ?_⟩
    rw [scaleBy,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf.value x) (abs_nonneg σ)
  | succ n ih =>
    rw [Controlled,scale_d σ (ctrl_diff hf)]
    exact ⟨differentiable_const σ |>.mul (ctrl_diff hf),ih hf.down,ih (ctrl_next hf)⟩

theorem ctrl_sign (hσ : |σ| = 1) (hf : Controlled n T f) :
    Controlled n T (scaleBy σ f) := by
  simpa only [hσ,one_mul] using ctrl_scale σ hf

theorem ctrl_d2 (hf : Controlled (n+2) T f) : Controlled n T (d2 f) :=
  ctrl_next (ctrl_next hf)

theorem scale_d2 (σ : ℝ) (hf : Controlled 2 T f) :
    d2 (scaleBy σ f) = scaleBy σ (d2 f) := by
  rw [d2,scale_d σ (ctrl_diff hf),scale_d σ (ctrl_diff (ctrl_next hf))]
  rfl

theorem ctrl_minus (hf : Controlled n T f) (hg : Controlled n H g) :
    Controlled n (T+H) (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using hf.sum hg.negate

theorem minus_d (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (fun x => f x-g x) = fun x => deriv f x - deriv g x :=
  funext fun x => ((hf x).hasDerivAt.sub (hg x).hasDerivAt).deriv

theorem minus_d2 (hf : Controlled 2 T f) (hg : Controlled 2 H g) :
    d2 (fun x => f x-g x) = fun x => d2 f x - d2 g x := by
  rw [d2,minus_d (ctrl_diff hf) (ctrl_diff hg),
    minus_d (ctrl_diff (ctrl_next hf)) (ctrl_diff (ctrl_next hg))]
  rfl

theorem pull_d (U : ArcParam) (t : ℝ) (hf : Differentiable ℝ f) :
    deriv (pullback U f t) = fun y => U.w y * pullback U (deriv f) t y := by
  funext x
  have he := (hf _).hasDerivAt.comp x ((U.regular x).add_const t)
  simpa only [Function.comp_def,mul_comm,pullback] using! he.deriv

theorem ctrl_pull (hf : Controlled (n+1) T f) (hw : Controlled n W U.w) (t : ℝ) :
    Controlled (n+1) (composeCost T W (n+1)) (pullback U f t) := by
  have hd (x : ℝ) := (ctrl_diff hf (U.t x+t)).hasDerivAt.comp x
    ((U.regular x).add_const t)
  rw [Controlled,composeCost,pull_d U t (ctrl_diff hf)]
  exact ⟨fun x => (hd x).differentiableAt,
    (ctrl_compose (U:=U) hf.down hw t).mono (le_max_left _ _),
    (hw.multiply (ctrl_compose (U:=U) (ctrl_next hf) hw t)).mono (le_max_right _ _)⟩

theorem critical_pull (hf : Controlled 2 T f) (hw : Controlled 1 W U.w)
    (ht : deriv f t = 0) :
    deriv (pullback U f t) 0 = 0 ∧
    d2 (pullback U f t) 0 = d2 f t * U.w 0 ^ 2 := by
  constructor
  · simp [pull_d U t (ctrl_diff hf),pullback,U.centered,ht]
  rw [d2,pull_d U t (ctrl_diff hf)]
  have hd := (ctrl_diff hw 0).hasDerivAt.mul
    (ctrl_diff (ctrl_pull (ctrl_next hf) hw.down t) 0).hasDerivAt
  erw [hd.deriv,pull_d U t (ctrl_diff (ctrl_next hf))]
  simp only [pullback,U.centered,zero_add,ht,d2]
  ring

theorem reduced_high (hq : 0 < gapRadius q)
    (hx : Controlled 5 H (F.travel q.1)) (hy : Controlled 5 H (F.travel q.2)) :
    Controlled 5 ((H+H)/gapRadius q) (reducedPhase F q) := by
  have hh := ctrl_scale (gapRadius q)⁻¹ (ctrl_minus hx hy)
  rw [abs_inv,abs_of_pos hq,mul_comm,← div_eq_mul_inv] at hh
  unfold scaleBy at hh
  unfold reducedPhase Optics.phase
  simpa only [div_eq_mul_inv,mul_comm,smul_eq_mul] using! hh

theorem weighted_d2 (hf : Controlled 4 T f) (h₅ : Controlled 5 (H/ρ) f)
    (hT : T ≤ M) (hH : H ≤ M) (hρ : 0 < ρ) (R : ℝ) :
    Weighted R M ρ (sample (d2 f)) := by
  refine ⟨sample_bound (ctrl_d2 hf) hT R,fun t _ => ?_⟩
  have hm := ctrl_d2 (ctrl_d2 h₅)
  refine ⟨_,(ctrl_diff hm t).hasDerivAt,?_⟩
  have hh := (le_div_iff₀ hρ).mp ((ctrl_next hm).value t)
  rw [mul_comm] at hh
  exact hh.trans hH

theorem compare_d2 (hf : Controlled 4 T f) (hg : Controlled 4 T g)
    (hh : Controlled 3 (H*ρ) (fun x => f x-g x))
    (hT : T ≤ M) (hH : H ≤ M) (hρ : 0 ≤ ρ) (R : ℝ) :
    Nearby R M ρ (sample (d2 f)) (sample (d2 g)) := by
  have h := ctrl_d2 hh
  rw [minus_d2 hf.down.down hg.down.down] at h
  have h' := ctrl_next h
  rw [minus_d (ctrl_diff (ctrl_d2 hf)) (ctrl_diff (ctrl_d2 hg))] at h'
  have hs := mul_le_mul_of_nonneg_right hH hρ
  intro t ht
  obtain ⟨hf₀,hf₁,_⟩ := sample_bound (ctrl_d2 hf) hT R t ht
  obtain ⟨hg₀,hg₁,_⟩ := sample_bound (ctrl_d2 hg) hT R t ht
  exact ⟨⟨hf₀,hg₀,(h.value t).trans hs⟩,⟨hf₁,hg₁,(h'.value t).trans hs⟩,False.elim⟩

#print axioms ctrl_pull
#print axioms critical_pull
#print axioms weighted_d2
#print axioms compare_d2
end Helmholtz.Simple.Upper.Adaptive
end
