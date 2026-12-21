import Helmholtz.Convexity
import GeWKBLaplace

/-!
Class C, Lemmas 5.2 and 5.5, source/main.tex 1478–1514, 1640–1659.
Exact first-order separation of the normalized distance using the
velocity of the actual conformal geodesic. No division of derivatives
by the Euclidean separation is used.
-/
noncomputable section
namespace Helmholtz.WFB1.Rays
open Helmholtz.Data Helmholtz.Convexity Helmholtz.Paper.WKB
open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff
set_option maxHeartbeats 1200000

def christoffel (n : Medium) (p : Plane × Plane) := accelerationTerm n p.1 p.2

def gauss (n : Medium) (x : Plane) :=
  -laplace (fun y ↦ Real.log (n.n y)) x / (2*n.n x)

variable {n : Medium} {x v θ Q : Plane} {ρ : ℝ} {z : ℝ → Plane × Plane}

theorem christoffel_regular (hn : ContDiff ℝ 4 n.n) :
    ContDiff ℝ 3 (christoffel n) := by
  have hd : ContDiff ℝ 3 (fderiv ℝ n.n) := hn.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 3 (gradient n.n) := (InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp hd
  have h₀ : ContDiff ℝ 3 n.n := hn.of_le (by norm_num)
  have hx : ContDiff ℝ 3 (fun z : Plane × Plane ↦ z.1) := contDiff_fst
  have hv : ContDiff ℝ 3 (fun z : Plane × Plane ↦ z.2) := contDiff_snd
  exact ((((hd.comp hx).clm_apply hv).div (h₀.comp hx) (fun z ↦ (n.pos z.1).ne')).smul hv).sub
    (((hv.norm_sq ℝ).div ((contDiff_const (c:=(2:ℝ))).mul (h₀.comp hx))
      (fun z ↦ mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (n.pos z.1).ne')).smul (hg.comp hx))

theorem gauss_regular (hn : ContDiff ℝ 4 n.n) : ContDiff ℝ 2 (gauss n) := by
  have hg : ContDiff ℝ 4 (fun x ↦ Real.log (n.n x)) := hn.log (fun x ↦ (n.pos x).ne')
  have hd : ContDiff ℝ 3 (fderiv ℝ (fun x ↦ Real.log (n.n x))) := hg.fderiv_right (by norm_num)
  have hh : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fun x ↦ Real.log (n.n x)))) :=
    hd.fderiv_right (by norm_num)
  have hv (w : Plane) : ContDiff ℝ 2 (fun x ↦
      fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (n.n y))) x w w) :=
    (hh.clm_apply contDiff_const).clm_apply contDiff_const
  unfold gauss
  simp_rw [laplace_two]
  exact ((hv _).add (hv _)).neg.div (contDiff_const.mul (hn.of_le (by norm_num)))
    (fun x ↦ mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (n.pos x).ne')

def kick (n : Medium) (X q : ℝ → Plane) :=
  ∫ s in (0:ℝ)..1, (1-s) • accelerationTerm n (X s) (q s)

theorem initial_velocity (hn : ContDiff ℝ 4 n.n) (hz : solution n x v z)
    (hend : (z 1).1 = x + ρ • θ) :
    v = ρ • θ + kick n (fun t ↦ (z t).1) (fun t ↦ (z t).2) := by
  let H := fun s : ℝ ↦ (z s).1 + (1-s) • (z s).2
  let g := fun s : ℝ ↦ (1-s) • christoffel n (z s)
  have hd (s : ℝ) (_ : s ∈ uIcc (0:ℝ) 1) : HasDerivAt H (-g s) s := by
    obtain ⟨hp,hv⟩ := components hz s
    convert! hp.add (((hasDerivAt_id' s).const_sub 1).smul hv) using 1
    simp only [g,christoffel,smul_neg,neg_smul,one_smul]
    abel
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun s ↦ (hz.2 s).continuousAt
  have hg : Continuous g :=
    (continuous_const.sub continuous_id).smul ((christoffel_regular hn).continuous.comp hc)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable _ _).neg
  rw [intervalIntegral.integral_neg] at he
  simp only [H,hend,hz.1,sub_self,zero_smul,add_zero,sub_zero,one_smul] at he
  change v = ρ • θ + ∫ s in (0:ℝ)..1, g s
  rw [← neg_inj,neg_add,he]
  abel

theorem normalized_initial (hn : ContDiff ℝ 4 n.n) (hz : solution n x v z)
    (hend : (z 1).1 = x + ρ • θ) (q : ℝ → Plane) (hq : ∀ t, (z t).2 = ρ • q t) :
    v = ρ • (θ + ρ • kick n (fun t ↦ (z t).1) q) := by
  have he (t : ℝ) : (1-t) • accelerationTerm n (z t).1 (z t).2 =
      (ρ^2) • ((1-t) • accelerationTerm n (z t).1 (q t)) := by
    rw [hq,smul_comm (ρ^2) (1-t)]
    congr 1
    rw [accelerationTerm,accelerationTerm,map_smul,smul_eq_mul,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs,smul_sub,smul_smul,smul_smul,smul_smul]
    congr 2 <;> ring
  rw [initial_velocity hn hz hend,smul_add,smul_smul,← sq]
  unfold kick
  simp_rw [he]
  rw [intervalIntegral.integral_smul]

def distanceSlope (a ρ : ℝ) (θ Q : Plane) :=
  a * (2 * ⟪θ,Q⟫ + ρ * ‖Q‖^2) / (1 + ‖θ + ρ • Q‖)

theorem distance_split (a ρ : ℝ) (hu : ‖θ‖ = 1) (Q : Plane) :
    a * ‖θ + ρ • Q‖ = a + ρ * distanceSlope a ρ θ Q := by
  have he : ‖θ + ρ • Q‖^2 = 1 + 2*ρ*⟪θ,Q⟫ + ρ^2 * ‖Q‖^2 := by
    rw [norm_add_sq_real,hu,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have hp : 0 < 1 + ‖θ + ρ • Q‖ := by positivity
  unfold distanceSlope
  field_simp
  linear_combination a * he

theorem slope_at_zero (n : Medium) (x : Plane) (hu : ‖θ‖ = 1) :
    distanceSlope (Real.sqrt (n.n x)) 0 θ ((1/2:ℝ) • accelerationTerm n x θ) =
      fderiv ℝ n.n x θ / (4 * Real.sqrt (n.n x)) := by
  have hp := Real.sqrt_pos.mpr (n.pos x)
  have he := energy_cancellation n x θ
  rw [hu,inner_neg_right] at he
  simp only [distanceSlope,zero_smul,add_zero,hu,zero_mul,real_inner_smul_right]
  field_simp
  rw [Real.sq_sqrt (n.pos x).le]
  linarith

#print axioms christoffel_regular
#print axioms gauss_regular
#print axioms initial_velocity
#print axioms normalized_initial
#print axioms distance_split
#print axioms slope_at_zero
end Helmholtz.WFB1.Rays
end
