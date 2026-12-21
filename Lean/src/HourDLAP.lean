import HourDOff
import ScHankelTransfer
import EscapeMasks

/-!
The free limiting absorption input for §4.3. This is the fixed
positive-energy radiation theorem for the Euclidean Laplacian, in the
normalization of the outgoing Green function of [CK]. Compare [HW],
the discussion of the outgoing inverse, and main.tex lines 927–939.
No variable coefficient, cutoff propagation, rate, or time integral
occurs in FreeLAP. Only the L² solution case is used here.

Writing the graph equation as (-h²Δ−E)u=f, the amplitude of the free
convolution is i/4. Thus it represents h²u. The coefficient in front
of the inverse of the unscaled equation is E/h²=k².
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Radial (Profile)
open Helmholtz.Direct.Cut (Medium Resolvent)
open Helmholtz.Direct.Comparison (freeField freeKernel freqKernel volDisk)
open Helmholtz.WaveWindow.Control (Canonical Contrast ballSource Eligible free_representation
  unit_eligible disk_unique exchange_resolvent volume_right strength)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Nontrapping.EscapeGraph (mask mask_ae)
open Helmholtz.HourD (ClassicalFacts row_estimate)

def weightedTail (f : Plane → ℂ) : Prop :=
  ∃ (L R : ℝ) (v : Signal), 1/2 < L ∧ ∀ᵐ y : Plane,
    R < ‖y‖ → f y = (decayWeight L y:ℂ)*conj (v y)

def FreeLAP (H : Profile) : Prop :=
  ∀ h k : ℝ, 0 < h → 0 < k → ∀ u g : Signal, free h u g →
    ∀ f : Plane → ℂ, weightedTail f →
    (∀ᵐ y : Plane, g y = ((h*k:ℝ):ℂ)^2 * u y + f y) →
    ∀ᵐ x : Plane, Integrable (fun y => freeKernel H k x y*f y) ∧
      (h:ℂ)^2 * u x = freeField H k f x

def restrictDisk (S : ℝ) (u : Signal) := mask (ball S) measurableSet_ball u

variable {H : Profile} {h k S E a : ℝ} {u g f z : Signal} {m : Medium}
    {G R P : Resolvent}

theorem restrictDisk_ae (S : ℝ) (u : Signal) :
    ∀ᵐ x : Plane, restrictDisk S u x = (ball S).indicator (fun y => u y) x :=
  mask_ae _ _ _

theorem compact_integral (c : ClassicalFacts H) (hk : 0 < k) (hS : 0 < S)
    (f : Signal) (x : Plane) :
    Integrable (fun y => freeKernel H k x y * ballSource S f y) := by
  obtain ⟨_,_,h⟩ := row_estimate c.nicholson c.relations hS hk
  have hi := (h x f).1
  have hj := (integrable_indicator_iff (show MeasurableSet (ball S)
    from measurableSet_ball)).mpr hi
  have hz : (k:ℂ)^2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
  refine (hj.const_mul (((k:ℂ)^2)⁻¹)).congr ?_
  filter_upwards with y
  by_cases hy : y ∈ ball S
  · rw [indicator_of_mem hy,ballSource,indicator_of_mem hy,freqKernel,mul_assoc,
      inv_mul_cancel_left₀ hz]
  simp [hy,ballSource]

theorem free_split (c : ClassicalFacts H) (lap : FreeLAP H) (hh : 0 < h) (hk : 0 < k)
    (hS : 0 < S) (hu : free h u g) (hz : weightedTail z)
    (heq : ∀ᵐ y : Plane, g y = ((h*k:ℝ):ℂ)^2 * u y + (ballSource S f y + z y)) :
    ∀ᵐ x : Plane, (h:ℂ)^2 * u x =
      freeField H k (ballSource S f) x + freeField H k z x := by
  let F (y : Plane) := ballSource S f y + z y
  have ht : weightedTail F := by
    obtain ⟨L,B,v,hl,hv⟩ := hz
    refine ⟨L,max B S,v,hl,?_⟩
    filter_upwards [hv] with y hy h
    have hb : y ∉ ball S := fun ha => (mem_ball.mp ha).not_ge
      ((le_max_right _ _).trans h.le)
    simp [F,ballSource,hb,hy ((le_max_left _ _).trans_lt h)]
  filter_upwards [lap h k hh hk u g hu F ht heq] with x hx
  have hi := compact_integral c hk hS f x
  have hj : Integrable (fun y => freeKernel H k x y * z y) := by
    refine (hx.1.sub hi).congr ?_
    filter_upwards with y
    simp [F,mul_add]
  rw [hx.2,freeField,freeField,freeField,← integral_add hi hj]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_add _ _ _)

theorem spectral_to_free (hh : 0 < h) (hE : (h*k)^2 = E) (hS : 3/2 < S)
    (he : Eligible a m) (hP : Contrast m 1 P)
    (hf : ∀ᵐ y : Plane, y ∉ ball S → f y = 0)
    (hu : stationary m h (E:ℂ) u (f+z)) :
    let v := (E:ℂ) • restrictDisk S u
    ∃ g, free h u g ∧ ∀ᵐ y : Plane,
      g y = ((h*k:ℝ):ℂ)^2 * u y + (ballSource S (f+P v) y + z y) := by
  intro v
  obtain ⟨g,hg,hq⟩ := hu
  refine ⟨g,hg,?_⟩
  filter_upwards [hq,hf,Lp.coeFn_add f z,Lp.coeFn_add f (P v),hP v,
    Lp.coeFn_smul (E:ℂ) (restrictDisk S u),restrictDisk_ae S u]
    with y h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁,h₃,Pi.add_apply,← Complex.ofReal_pow,hE,ballSource]
  by_cases hy : y ∈ ball S
  · rw [indicator_of_mem hy,h₄,Pi.add_apply,h₅,show v y = _ from h₆,
      Pi.smul_apply,smul_eq_mul,h₇,indicator_of_mem hy,Pi.one_apply,Complex.ofReal_one]
    ring
  have hmy := he.2.2 y (hS.trans_le (le_of_not_gt (mt mem_ball.mpr hy)))
  rw [indicator_of_notMem hy,hmy,Complex.ofReal_one,h₂ hy]
  ring

theorem lap_cut (c : ClassicalFacts H) (lap : FreeLAP H) (hh : 0 < h) (hk : 0 < k)
    (hE : (h*k)^2 = E) (hS : 3/2 < S) (he : Eligible a m) (hP : Contrast m 1 P)
    (hg : Canonical G 1 k S) (hf : ∀ᵐ y : Plane, y ∉ ball S → f y = 0)
    (hu : stationary m h (E:ℂ) u (f+z)) (hz : weightedTail z) :
    let v := (E:ℂ) • restrictDisk S u
    ∀ᵐ x : Plane, (v-outgoing k G (f+P v)) x =
      (ball S).indicator (fun y => (k:ℂ)^2 * freeField H k z y) x := by
  intro v
  obtain ⟨g,hg',hr⟩ := spectral_to_free hh hE hS he hP hf hu
  have ht := free_split c lap hh hk (show 0 < S by linarith) hg' hz hr
  filter_upwards [ht,Lp.coeFn_sub v (outgoing k G (f+P v)),
    Lp.coeFn_smul (E:ℂ) (restrictDisk S u),restrictDisk_ae S u,
    Lp.coeFn_smul ((k:ℂ)^2) (G (f+P v)),
    free_representation (disk_unique c.unique) c.green hg hk hS (f+P v)]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₂,Pi.sub_apply,show v x = _ from h₃,Pi.smul_apply,smul_eq_mul,h₄,
    show outgoing k G (f+P v) x = _ from h₅,Pi.smul_apply,smul_eq_mul,h₆]
  by_cases hx : x ∈ ball S
  · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx,
      show (E:ℂ) = (k:ℂ)^2*(h:ℂ)^2 by rw [← hE]; push_cast; ring,mul_assoc,h₁]
    ring
  simp [hx]

#print axioms free_split
#print axioms spectral_to_free
#print axioms lap_cut
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
