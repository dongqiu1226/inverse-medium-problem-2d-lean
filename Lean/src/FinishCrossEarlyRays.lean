import FinishCrossEarlyClosure
import ScProjectedHessian
import HourDFlight

/-! Consequences of Lemma 2.1, main.tex 409–426. The weight in
ConvexBall is m dx², so the factor m cancels exactly in the optical
speed. A finite family of bounded potentials gives a single escape
time in both time directions, even when the energy has no upper cap. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open Helmholtz.Data (Medium Plane)
open Helmholtz.HourD
open Helmholtz.Concentration.Virial (energy solves energy_conserved flatOutside)
open Helmholtz.Concentration.Shortening (metricHessian)
open Helmholtz.Concentration.Shortening.Rounding (Positive)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (ConvexBall Bounds global_exists)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.EscapeGraph (velocity)
open Helmholtz.Nontrapping.ShellGain.Arc (common_large)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (projected_hessian mass_anywhere average_taylor shift_solution no_reversed_return)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Paper.SmoothRows (smoothAt)
namespace Helmholtz.Main.SectionTwo

variable {m f : Plane → ℝ} {X P : ℝ → Plane} {c a b M E s t R B : ℝ}
    {S : Set Medium} {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem optical_average (hd : ContDiff ℝ 1 m) (hm : ∀ x, 0 < m x)
    (ho : solves m X P) (hf : ContDiff ℝ ∞ f) (hc : 0 < c) (hv : ConvexBall m f R c)
    (ht : 0 ≤ t) (hi : ∀ u ∈ Icc (-t) t, ‖X u‖ ≤ R) :
    2*f (X 0) + 4*c*energy m X P 0*t^2 ≤ f (X (-t)) + f (X t) := by
  let v := fun u => fderiv ℝ f (X u) (velocity m X P u)
  let w := fun u => metricHessian m f (X u) (velocity m X P u)
  have hd' := hd.differentiable one_ne_zero
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hp (u) (hu : u ∈ Icc (-t) t) : Positive m f 0 (X u) := by
    refine ⟨⟨Eventually.of_forall (hf.differentiable (by simp)),
      hf'.differentiable (by simp) _⟩,?_⟩
    intro y
    rw [zero_mul]
    exact (mul_nonneg hc.le (mul_nonneg (hm _).le (sq_nonneg _))).trans (hv _ (hi u hu) y)
  apply average_taylor (f:=fun u => f (X u)) (v:=v) (w:=w) ht
  · exact fun u hu => (hp u hu).1.first.hasFDerivAt.comp_hasDerivAt u (ho u).1
  · exact fun u hu => projected_hessian hd' hm ho (hp u hu)
  intro u hu
  refine le_trans ?_ (hv (X u) (hi u hu) (velocity m X P u))
  rw [velocity,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mass_anywhere hd' hm ho rfl]
  apply le_of_eq
  field_simp [(hm (X u)).ne'] <;> ring

theorem optical_separation (hd : ContDiff ℝ 1 m) (hm : ∀ x, 0 < m x)
    (ho : solves m X P) (hf : ContDiff ℝ ∞ f) (hc : 0 < c) (hv : ConvexBall m f R c)
    (ht : 0 ≤ t) (hi : ∀ u ∈ Icc (-t) t, ‖X u‖ ≤ R) (hxy : X (-t) = X t) :
    2*c*energy m X P 0*t^2 ≤ f (X t)-f (X 0) := by
  have h := optical_average hd hm ho hf hc hv ht hi
  rw [hxy] at h
  linarith only [h]

/-- An upper bound for the squared duration between any two visits.
The initial point need not be inside the ball. -/
theorem duration (hb : Bounds m M) (hd : ContDiff ℝ 1 m) (hout : flatOutside m R)
    (ho : solves m X P) (hE : 0 < E) (he : E ≤ energy m X P 0)
    (hf : ContDiff ℝ ∞ f) (hc : 0 < c) (hv : ConvexBall m f R c)
    (hB : ∀ x, ‖x‖ ≤ R → |f x| ≤ B)
    (ht : s ≤ t) (h₁ : ‖X s‖ ≤ R) (h₂ : ‖X t‖ ≤ R) :
    c*E*(t-s)^2 ≤ 4*B := by
  let r := (s+t)/2
  let d := (t-s)/2
  have hd' : 0 ≤ d := div_nonneg (sub_nonneg.mpr ht) (by norm_num)
  have hi (u) (hu : u ∈ Icc (-d) d) : ‖X (r+u)‖ ≤ R := by
    apply Flight.in_ball hb hd hout ho (hE.trans_le he) h₁ h₂
    unfold d at hu
    unfold r
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have h := optical_average hd hb.pos (shift_solution ho r) hf hc hv hd' hi
  have he' : energy m (fun u => X (r+u)) (fun u => P (r+u)) 0 = energy m X P 0 :=
    energy_conserved (hd.differentiable one_ne_zero) hb.pos ho 0 (r+0)
  change 2*f (X (r+0)) + 4*c*energy m (fun u => X (r+u)) (fun u => P (r+u)) 0*d^2 ≤
    f (X (r + -d)) + f (X (r+d)) at h
  rw [he',show r + -d = s by unfold r d; ring,show r+d = t by unfold r d; ring,add_zero] at h
  have hr : ‖X r‖ ≤ R := by
    simpa only [add_zero] using hi 0 ⟨neg_nonpos.mpr hd',hd'⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc.le) (sq_nonneg (t-s))).trans ?_
  rw [show 4*c*energy m X P 0*d^2 = c*energy m X P 0*(t-s)^2 by unfold d; ring] at h
  linarith only [h,(abs_le.mp (hB _ h₁)).2,(abs_le.mp (hB _ h₂)).2,(abs_le.mp (hB _ hr)).1]

theorem eligible_bounds (ha : 0 < a) (hm : Eligible a m) : ∃ M : ℝ, Bounds m M := by
  let K := closedBall (0:Plane) (3/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hm.1.continuous.continuousOn
  obtain ⟨d,hd⟩ := hK.exists_bound_of_continuousOn
    (hm.1.continuous_fderiv one_ne_zero).continuousOn
  let M := max (max 1 b) (max (1/a) d)
  have hM : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨M,hM,fun x => ha.trans_le (hm.2.1 x),?_,?_,?_⟩
  · intro x
    rcases le_or_gt ‖x‖ (3/2) with hx|hx
    · exact (le_abs_self _).trans ((show |m x| ≤ b by
        simpa using hb x (show x ∈ K by simpa [K] using hx)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    rw [hm.2.2 x hx]
    exact hM
  · intro x
    exact (one_div_le_one_div_of_le ha (hm.2.1 x)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  intro x
  rcases le_or_gt ‖x‖ (3/2) with hx|hx
  · exact (hd x (by simpa [K] using hx)).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [hm.2.2.deriv hx,norm_zero]
  exact zero_le_one.trans hM

theorem closure_no_reverse (o : CoreOptics) (ha : 0 < a)
    (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u)
    (hm : m ∈ limits S a b) (ho : solves m X P) (he : 0 < energy m X P 0)
    (hx : X s = X t) : P s ≠ -P t := by
  have hu := ((lemma_2_1_family o ha hb hM hp).2.2 m hm).2.1.2.1
  exact no_reversed_return hu (hm.1.differentiable one_ne_zero)
    (fun x => ha.trans_le (hm.2.1 x).1) ho he hx

/-- The scale bound is chosen before the energy floor. At every scale
including the upper endpoint, each initial state generates a ray.
The escape time is valid for all choices of such a ray. -/
theorem uniform_escape (o : CoreOptics) (ha : 0 < a)
    (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u)
    (he : Escapes S) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hR : 3/2 < R) :
    ∃ H : ℝ, 0 < H ∧
      (∀ m ∈ enlarged (limits S a b) μ H, ∀ x p : Plane,
        ∃ X P : ℝ → Plane, X 0 = x ∧ P 0 = p ∧ solves m X P) ∧
      ∀ E : ℝ, 0 < E → ∃ T : ℝ, 0 < T ∧
      ∀ m ∈ enlarged (limits S a b) μ H, ∀ X P : ℝ → Plane, solves m X P →
      E ≤ energy m X P 0 → ‖X 0‖ ≤ R → ∀ t : ℝ, T ≤ |t| → R < ‖X t‖ := by
  classical
  obtain ⟨L,hL,hd,hh⟩ := joint_modulus o hM hp
  have hv := potentials o ha hb hM hp he
  obtain ⟨G,H,hH,_,hZ,hs,_,hg⟩ := smoothing hμ ha hb hL hd hh hv
  obtain ⟨N,f,c,H',hc,hH',hf,hf'⟩ := finite_potentials
    (Helmholtz.Nontrapping.ShellGain.Arc.limits_cohort ha hb hL hd hh) hv hμ
    (show 1 < R by linarith)
  have herr (m) (hm : m ∈ enlarged (limits S a b) μ (min H H')) :
      Eligible (min a 1 / 2) m ∧ ∃ i, ConvexBall m (f i) R c := by
    rcases hm with hm|⟨u,hu,h,hk,rfl⟩
    · obtain ⟨i,hi,_⟩ := hf' m hm
      exact ⟨(hg m (hZ hm)).1,i,hi⟩
    obtain ⟨i,_,hi⟩ := hf' u hu
    have h₁ := hk.2.trans (min_le_left _ _)
    have h₂ := hk.2.trans (min_le_right _ _)
    exact ⟨(hg _ (hs u hu h ⟨hk.1,h₁⟩)).1,i,hi h ⟨hk.1,h₂⟩⟩
  have hK := isCompact_closedBall (0:Plane) R
  choose B hB using fun i => hK.exists_bound_of_continuousOn (hf i).1.continuous.continuousOn
  obtain ⟨D,hD,hD'⟩ := common_large B
  have hcap (i : Fin N) (x : Plane) (hx : ‖x‖ ≤ R) : |f i x| ≤ D := by
    simpa using (hB i x (by simpa using hx)).trans (hD' i)
  refine ⟨min H H',lt_min hH hH',?_,?_⟩
  · intro m hm
    have he' := (herr m hm).1
    obtain ⟨A,hA⟩ := eligible_bounds (show 0 < min a 1 / 2 by positivity) he'
    exact global_exists o.peano hA he'.1
  intro E hE
  let T := 1 + 4*D/(c*E)
  have hD₀ := zero_lt_one.trans_le hD
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hT' : 4*D < c*E*T := by
    rw [mul_comm (c*E) T]
    exact (div_lt_iff₀ (mul_pos hc hE)).mp (by unfold T; linarith)
  refine ⟨T,zero_lt_one.trans_le hT,?_⟩
  intro m hm X P ho hE' hx t ht
  obtain ⟨hm',i,hi⟩ := herr m hm
  obtain ⟨A,hA⟩ := eligible_bounds (show 0 < min a 1 / 2 by positivity) hm'
  have hout : flatOutside m R := fun x h => hm'.2.2 x (hR.trans h)
  have hu {s t : ℝ} (hst : s ≤ t) (h₁ : ‖X s‖ ≤ R) (h₂ : ‖X t‖ ≤ R) :=
    duration hA hm'.1 hout ho hE hE' (hf i).1 hc hi (hcap i) hst h₁ h₂
  by_contra! ht'
  have hle : c*E*t^2 ≤ 4*D := by
    rcases le_total 0 t with h|h
    · simpa using hu h hx ht'
    simpa using hu h ht' hx
  have hsq := mul_le_mul_of_nonneg_left (hT.trans ht) (abs_nonneg t)
  rw [mul_one,← sq,sq_abs] at hsq
  have hs : T ≤ t^2 := ht.trans hsq
  exact hT'.not_ge ((mul_le_mul_of_nonneg_left hs (mul_pos hc hE).le).trans hle)

#print axioms optical_separation
#print axioms closure_no_reverse
#print axioms uniform_escape
#print axioms optical_average
#print axioms duration
#print axioms eligible_bounds
end Helmholtz.Main.SectionTwo
end
