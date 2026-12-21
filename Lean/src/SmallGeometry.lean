import FlightTimes
import UniformEscape

/- A sufficient smallness condition for the explicit perturbations in
Section 5. The hypotheses concern the perturbation and its derivatives,
so that neither existence nor separation is part of the input. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

def allLaunches (m : Plane → ℝ) : Prop :=
  ∀ x p : Plane, ‖p‖^2 = m x →
    ∃ X P : ℝ → Plane, X 0 = x ∧ P 0 = p ∧ solves m X P ∧
      (∀ t, energy m X P t = 1) ∧
      ∀ Y Q : ℝ → Plane, Y 0 = x → Q 0 = p → solves m Y Q → X = Y ∧ P = Q

def hitUnique (m : Plane → ℝ) : Prop :=
  ∀ X P Y Q : ℝ → Plane, solves m X P → solves m Y Q →
    energy m X P 0 = 1 → energy m Y Q 0 = 1 → X 0 = Y 0 →
    ∀ t s : ℝ, 0 < t → 0 < s → X t = Y s → ‖X 0‖ ≤ 1/2 → ‖X t‖ ≤ 1/2 →
      t = s ∧ X = Y ∧ P = Q

theorem launches_of_coefficient {m : Plane → ℝ} {C : ℝ} (hm : Coefficient m C) :
    allLaunches m := by
  intro x p hp
  obtain ⟨X,P,hx,hq,h,he⟩ := hamilton_exists hm x p hp
  refine ⟨X,P,hx,hq,h,he,?_⟩
  intro Y Q hy hr k
  have he' : energy m Y Q 0 = 1 := by rw [energy,hy,hr,hp,div_self (hm.pos x).ne']
  exact hamilton_unique hm h k (he 0) he' (hx.trans hy.symm) (hq.trans hr.symm)

theorem unit_launch {m : Plane → ℝ} {C : ℝ} (hm : Coefficient m C) (x : Plane) :
    ∃ X P : ℝ → Plane, X 0 = x ∧ solves m X P ∧ ∀ t, energy m X P t = 1 := by
  let p : Plane := !₂[Real.sqrt (m x),0]
  have hp : ‖p‖^2 = m x := by
    rw [plane_norm_square]
    simp [p,Moments.point_eq,Real.sq_sqrt (hm.pos x).le]
  obtain ⟨X,P,hx,_,h,he⟩ := hamilton_exists hm x p hp
  exact ⟨X,P,hx,h,he⟩

theorem small_control {g : Plane → ℝ} (hg : ContDiff ℝ 2 g)
    (hj : ∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ 1/2000) :
    let m := fun z => 1 + g z
    Differentiable ℝ m ∧ (∀ z, |m z-1| ≤ 1/2000) ∧
      (∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000) ∧ (∀ z, 1/2 ≤ m z ∧ m z ≤ 2) ∧
      (∀ z, 0 < m z) ∧ (∀ z w, |m z-m w| ≤ ‖z-w‖/2000) ∧
      ∀ z w, ‖fderiv ℝ m z-fderiv ℝ m w‖ ≤ ‖z-w‖/2000 := by
  let m := fun z => 1 + g z
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg' : Differentiable ℝ m := by unfold m; fun_prop
  have hder (z : Plane) : fderiv ℝ m z = fderiv ℝ g z :=
    ((hd z).hasFDerivAt.const_add 1).fderiv
  have hzero (z : Plane) : |m z-1| ≤ 1/2000 := by
    simpa [m,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hj 0 (by decide) z
  have hone (z : Plane) : ‖fderiv ℝ m z‖ ≤ 1/2000 := by
    rw [hder]
    simpa only [norm_iteratedFDeriv_one] using hj 1 (by decide) z
  have hval (z : Plane) : 1/2 ≤ m z ∧ m z ≤ 2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hzero z)
    constructor <;> linarith
  have hpos (z : Plane) : 0 < m z := (by norm_num : (0:ℝ) < 1/2).trans_le (hval z).1
  have hf (x y : Plane) : |m x-m y| ≤ ‖x-y‖/2000 := by
    rw [← Real.norm_eq_abs]
    have ht := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg' z) (fun z _ => hone z) (mem_univ y) (mem_univ x)
    exact ht.trans_eq (by ring)
  have hD (x y : Plane) : ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ ‖x-y‖/2000 := by
    rw [hder,hder]
    exact (gradient_lipschitz hg (hj 2 le_rfl) x y).trans_eq (by ring)
  exact ⟨hg',hzero,hone,hval,hpos,hf,hD⟩

def collar : Set Plane := closedBall (0:Plane) (1/2)

theorem disk_collar : K ⊆ collar :=
  Metric.closedBall_subset_closedBall (by norm_num : (1:ℝ)/3 ≤ 1/2)

theorem collar_geometry {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (hs : tsupport g ⊆ collar)
    (hj : ∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ 1/2000) :
    let m := fun z => 1 + g z
    Coefficient m 2 ∧ (∀ z, 1/2 ≤ m z ∧ m z ≤ 2) ∧
      allLaunches m ∧ escapes m ∧ hitUnique m ∧
      (∀ z, ‖fderiv ℝ m z‖*‖z‖ ≤ m z) := by
  let m := fun z => 1 + g z
  obtain ⟨hg',hzero,hone,hval,hpos,hf,hD⟩ := small_control hg hj
  have hder (z : Plane) : fderiv ℝ m z = fderiv ℝ g z :=
    (((hg.differentiable (by norm_num)) z).hasFDerivAt.const_add 1).fderiv
  have hc : Coefficient m 2 :=
    ⟨by norm_num,hg',hpos,fun z => (hval z).2,
      fun z => (div_le_iff₀ (hpos z)).mpr (by linarith [(hval z).1]),
      fun z => (hone z).trans (by norm_num),
      fun x y => (hD x y).trans (by linarith [norm_nonneg (x-y)])⟩
  have hv (x : Plane) : ‖fderiv ℝ m x‖ * ‖x‖ ≤ m x := by
    by_cases hx : x ∈ collar
    · change x ∈ closedBall (0:Plane) (1/2) at hx
      rw [mem_closedBall,dist_zero_right] at hx
      have hb := mul_le_mul (hone x) hx (norm_nonneg x) (by norm_num)
      linarith [(hval x).1]
    have ho := congrArg norm (zero_derivative_off_support
      (show x ∉ tsupport g from fun hh => hx (hs hh)) 1)
    rw [norm_iteratedFDeriv_one,norm_zero] at ho
    rw [hder,ho,zero_mul]
    exact (hpos x).le
  refine ⟨hc,hval,launches_of_coefficient hc,?_,?_,hv⟩
  · intro X P h R s t he hx ht
    exact no_return hg' hpos hc.upper hv h he hx ht
  intro X P Y Q h k he hk hx t s ht hu hy hstart hfinish
  obtain ⟨hts,hp,_⟩ := same_hit hg' hzero hone hf hD hv h k he hk hx ht hu hy hstart hfinish
  exact ⟨hts,hamilton_unique hc h k he hk hx hp⟩

theorem small_geometry {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (hs : tsupport g ⊆ K)
    (hj : ∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ 1/2000) :
    let m := fun z => 1 + g z
    Coefficient m 2 ∧ (∀ z, 1/2 ≤ m z ∧ m z ≤ 2) ∧
      allLaunches m ∧ escapes m ∧ hitUnique m := by
  obtain ⟨hc,hv,ha,he,hu,_⟩ := collar_geometry hg (hs.trans disk_collar) hj
  exact ⟨hc,hv,ha,he,hu⟩

#print axioms launches_of_coefficient
#print axioms unit_launch
#print axioms small_control
#print axioms disk_collar
#print axioms collar_geometry
#print axioms small_geometry
end Helmholtz.Concentration.Virial
end
