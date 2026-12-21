import CircularGraf

/-!
Lemmas 5.1 and 5.4. Pass from the angular scattering integral to the
endpoint arclength square. The source normalization contributes 8πk
and the two boundary factors contribute b².
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift
open scoped ComplexConjugate

def boundaryLength (b : ℝ) := b * periodR
def normalize (b k : ℝ) (Z : Signal) : Signal :=
  fun x y => (farPrefactor k)⁻¹ * Z (x/b) (y/b)

theorem arclength_change {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ s in (0:ℝ)..boundaryLength b, f (s/b)) =
      b * ∫ t in (0:ℝ)..2*π, f t := by
  have he : (fun s => f (s/b)) = fun s => f (b⁻¹*s) := by
    funext s
    rw [div_eq_inv_mul]
  rw [he,intervalIntegral.integral_comp_mul_left f (inv_ne_zero hb.ne'),
    inv_inv,mul_zero,boundaryLength,inv_mul_cancel_left₀ hb.ne',smul_eq_mul]
  rfl

theorem square_change {b : ℝ} (hb : 0 < b) (G : Phase) :
    boxMass (boundaryLength b) (fun x y => G (x/b) (y/b)) =
      b^2 * boxMass (2*π) G := by
  unfold boxMass
  simp_rw [fun x => arclength_change hb (G (x/b))]
  rw [intervalIntegral.integral_const_mul,arclength_change hb
    (fun x => ∫ y in (0:ℝ)..2*π, G x y)]
  ring

theorem normalized_energy {b k : ℝ} (hb : 0 < b) (hk : 0 < k)
    {Z : Signal} (hz : Continuous (Function.uncurry Z)) :
    boxMass (boundaryLength b) (signalMass (normalize b k Z)) =
      8*π*b^2 * (k * areaEnergy Z) := by
  have he : signalMass (normalize b k Z) =
      fun x y => (8*π*k) * signalMass Z (x/b) (y/b) := by
    funext x y
    rw [signalMass,normalize,norm_mul,mul_pow,norm_inv,inv_pow,prefactor_sq hk,
      one_div,inv_inv]
    rfl
  rw [he,PhaseLift.box_scale (fun x y => signalMass Z (x/b) (y/b)),square_change hb (signalMass Z),
    energy_box hz]
  ring

theorem normalized_mem {b k : ℝ} (hb : 0 < b)
    {Z : Signal} (hz : Continuous (Function.uncurry Z)) :
    IntegrableBox (boundaryLength b) (signalMass (normalize b k Z)) := by
  have ht : Continuous (fun x : Pair => (x.1/b,x.2/b)) := by fun_prop
  have hc : Continuous (Function.uncurry (normalize b k Z)) := continuous_const.mul (hz.comp ht)
  have h : Joint (signalMass (normalize b k Z)) := hc.norm.pow 2
  have hL : 0 ≤ boundaryLength b := mul_nonneg hb.le period_pos.le
  refine ⟨Filter.Eventually.of_forall (fun x =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp
      ((joint_left h x).intervalIntegrable _ _)),?_⟩
  have ho := joint_outer h hL
  simp_rw [intervalIntegral.integral_of_le hL] at ho
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp (ho.intervalIntegrable _ _)

theorem angular_observation {b k : ℝ} (hb : 0 < b) (hk : 0 < k)
    {Z : Signal} (hz : Continuous (Function.uncurry Z))
    {A B u v : Phase} (hc : Joint (u-v))
    (hr : IntegrableBox (boundaryLength b)
      (signalMass (remainder (normalize b k Z) A B u v k)))
    {m : ℝ} (ha : ∀ᵐ x ∂edgeMeasure (boundaryLength b),
      ∀ᵐ y ∂edgeMeasure (boundaryLength b), u x y = v x y ∨ m ≤ A x y * B x y) :
    m * boxMass (boundaryLength b) (discrepancy (scaled k (u-v))) ≤
      2 * (8*π*b^2 * (k*areaEnergy Z) + boxMass (boundaryLength b)
        (signalMass (remainder (normalize b k Z) A B u v k))) := by
  have hl : 0 ≤ boundaryLength b := mul_nonneg hb.le period_pos.le
  have hh := observation hl hc (normalized_mem hb hz) hr ha
  rw [normalized_energy hb hk hz] at hh
  exact hh

#print axioms arclength_change
#print axioms square_change
#print axioms normalized_energy
#print axioms normalized_mem
#print axioms angular_observation
end Helmholtz.Simple.CircularData
end
