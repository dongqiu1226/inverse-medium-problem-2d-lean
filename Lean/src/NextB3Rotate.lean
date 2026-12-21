import NextB3Lift
import NextB3Draw

/-! The first spatial variation is a sinusoid in the lifted angle.
Its orientation can be either sign. This does not require a globally
continuous choice of an argument at the moving point. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary Helmholtz.Paper.WKB
open Helmholtz.Concentration (direction)
open Helmholtz.Concentration.P1S5Geometry (polar_coordinates asNumber)
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 1800000

variable {f g : ℝ → ℝ} {a A H m W b r σ : ℝ} {V : ℝ → Plane} {e : Plane}
  {q : PairX} {F : Optics}

theorem same_sign (ha : 0 < a) (hf : Continuous f) (hl : ∀ x, a ≤ |f x|)
    (h₀ : 0 ≤ f 0) (x : ℝ) : a ≤ f x := by
  have hx : 0 ≤ f x := by
    by_contra! hh
    have hz : ∃ z, f z = 0 := by
      rcases le_total x 0 with h|h
      · obtain ⟨z,_,hz⟩ := intermediate_value_Icc h hf.continuousOn
          (show (0:ℝ) ∈ Icc (f x) (f 0) from ⟨hh.le,h₀⟩)
        exact ⟨z,hz⟩
      obtain ⟨z,_,hz⟩ := intermediate_value_Icc' h hf.continuousOn
        (show (0:ℝ) ∈ Icc (f x) (f 0) from ⟨hh.le,h₀⟩)
      exact ⟨z,hz⟩
    obtain ⟨z,hz⟩ := hz
    have hu := hl z
    rw [hz,abs_zero] at hu
    exact ha.not_ge hu
  exact (hl x).trans_eq (abs_of_nonneg hx)

theorem orient_speed (ha : 0 < a) (hf : Controlled 3 A f) (hl : ∀ x, a ≤ |f x|) :
    ∃ σ, |σ| = (1:ℝ) ∧ Controlled 3 A (scaleBy σ f) ∧ ∀ x, a ≤ σ*f x := by
  rcases le_total 0 (f 0) with h|h
  · exact ⟨1,abs_one,ctrl_sign abs_one hf,fun x => by rw [one_mul]; exact same_sign ha hf.cont hl h x⟩
  have hu : |(-1:ℝ)| = 1 := by simp
  have hh := ctrl_sign hu hf
  exact ⟨-1,hu,hh,same_sign ha hh.cont (fun x => by simpa [scaleBy] using hl x)
    (by simpa [scaleBy] using h)⟩

theorem rotor (hσ : |σ| = 1) (hd : ∀ x, HasDerivAt V (σ • quarter (V x)) x)
    (hu : ‖V 0‖ = 1) (he : ‖e‖ = 1) :
    ∃ b : ℝ, (fun x => inner ℝ (V x) e) = cosine 1 b := by
  let p := fun x => inner ℝ (V x) e
  let q := fun x => -σ*inner ℝ (quarter (V x)) e
  have hs : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have hp (x : ℝ) : HasDerivAt p (-q x) x := by
    convert pair_derivative (hd x) (hasDerivAt_const x e) using 1 <;> try rfl
    rw [real_inner_smul_left,inner_zero_right]
    unfold q
    ring
  have hq (x : ℝ) : HasDerivAt q (p x) x := by
    have hh := pair_derivative (quarter.hasFDerivAt.comp_hasDerivAt x (hd x))
      (hasDerivAt_const x e)
    convert hh.const_mul (-σ) using 1 <;> try rfl
    rw [map_smul,quarter_twice,real_inner_smul_left,inner_neg_left,inner_zero_right]
    unfold p
    linear_combination -inner ℝ (V x) e * hs
  have h₀ : p 0 ^ 2 + q 0 ^ 2 = 1 := by
    have hh := frame_squares e (V 0)
    rw [hu,he,real_inner_comm (V 0) e,real_inner_comm (quarter (V 0)) e] at hh
    unfold p q
    rw [mul_pow,neg_sq,hs,one_mul]
    simpa using hh
  let z : Plane := !₂[p 0,q 0]
  have hz : ‖z‖ = 1 := by
    have hw : ‖z‖^2 = 1 := by rw [coord_norm]; exact h₀
    nlinarith [norm_nonneg z]
  let b := (asNumber z).arg
  have hd₀ : direction b = z := by simpa only [hz,one_smul] using polar_coordinates z
  have hp₀ : cosine 1 b 0 = p 0 := by
    rw [cosine,one_mul,zero_add]
    exact congrArg (fun x : Plane => x 0) hd₀
  have hq₀ : sine 1 b 0 = q 0 := by
    rw [sine,one_mul,zero_add]
    exact congrArg (fun x : Plane => x 1) hd₀
  let E := fun x => (p x-cosine 1 b x)^2+(q x-sine 1 b x)^2
  have hD (x : ℝ) : HasDerivAt E 0 x := by
    convert (((hp x).sub (cosine_diff 1 b x)).pow 2).add
      (((hq x).sub (sine_diff 1 b x)).pow 2) using 1 <;> try rfl
    norm_num
    <;> ring
  refine ⟨b,funext fun x => ?_⟩
  have hv := is_const_of_deriv_eq_zero (f:=E) (fun t => (hD t).differentiableAt)
    (fun t => (hD t).deriv) x 0
  unfold E at hv
  rw [hp₀,hq₀] at hv
  change p x = _
  nlinarith [sq_nonneg (q x-sine 1 b x),sq_nonneg (p x-cosine 1 b x)]

def speedCost (a A : ℝ) := max 1 (liftCost (inverseCap a A 3) 3)

theorem angle_from_spin (ha : 0 < a) (hV : ∀ x, ‖V x‖ = 1) (he : ‖e‖ = 1)
    (hd : ∀ x, HasDerivAt V (f x • quarter (V x)) x)
    (hf : Controlled 3 A f) (hl : ∀ x, a ≤ |f x|)
    (hw : speedCost a A ≤ W) (hm : m ≤ A⁻¹) (hr : m ≤ |r|) (hH : |r| ≤ H)
    (h : firstModel F q = fun x => r * inner ℝ (V x) e) : AngleLaw F q m W H := by
  obtain ⟨σ,hσ,hc,hh⟩ := orient_speed ha hf hl
  intro t
  obtain ⟨U,hu,hv,hd'⟩ := lifted ha hc hh t
  let L := fun x => V (U.t x+t)
  have hL (x : ℝ) : HasDerivAt L (σ • quarter (L x)) x := by
    have heq := hd' x
    rw [scaleBy] at heq
    have he' : U.w x * f (U.t x+t) = σ := by
      have hs : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
      linear_combination σ * heq - U.w x * f (U.t x+t) * hs
    have ha := (hd (U.t x+t)).scomp x ((U.regular x).add_const t)
    rw [smul_smul,he'] at ha
    exact ha
  obtain ⟨b,hb⟩ := rotor hσ hL (hV _) he
  refine ⟨U,r,b,hu.mono ((le_max_right _ _).trans hw),fun x => hm.trans (hv x),hr,hH,?_⟩
  funext x
  have hc' : inner ℝ (V (U.t x+t)) e = Real.cos (x+b) := by
    simpa only [cosine,one_mul] using congrFun hb x
  rw [pullback,h]
  dsimp only
  rw [hc']
  rfl

#print axioms angle_from_spin
end Helmholtz.Simple.Upper.Adaptive
end
