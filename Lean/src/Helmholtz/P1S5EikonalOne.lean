import Helmholtz.P1S5ProjectSpatial

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
Evaluate the actual two first spatial derivatives of the leading
plane wave. The energy uses the bilinear, not Hermitian, product.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open Helmholtz.Concentration AddCircle Real
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1250000

def spatialEnergy (Φ : PhaseJet) (j : ℕ) (z : Plane) (t : ℝ) :=
  ∑ i ∈ Finset.range (j+1), ∑ l : Fin 2,
    (fderiv ℝ (fun w => Φ i w t) z (basisVec l)) *
      (fderiv ℝ (fun w => Φ (j-i) w t) z (basisVec l))

variable {Φ : PhaseJet} {z : Plane} {t : ℝ} {F : Plane → Wave} {X Y : Wave}

theorem base_dx (h : ∀ w, Φ 0 w t = (inner ℝ w (direction t):ℂ)) (z : Plane) (l : Fin 2) :
    fderiv ℝ (fun w => Φ 0 w t) z (basisVec l) = (direction t l:ℂ) := by
  let L := Complex.ofRealCLM.comp (innerSL ℝ (direction t))
  have he : (fun w => Φ 0 w t) = ⇑L := by
    funext w
    rw [h,real_inner_comm]
    rfl
  rw [he,L.fderiv]
  change (inner ℝ (direction t) (basisVec l) : ℂ) = _
  rw [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.inner_apply]
  fin_cases l <;> simp [basisVec]

theorem energy_zero (h : ∀ w, Φ 0 w t = (inner ℝ w (direction t):ℂ)) (z : Plane) :
    spatialEnergy Φ 0 z t = 1 := by
  simp only [spatialEnergy,Nat.zero_add,Finset.range_one,Finset.sum_singleton,
    Nat.sub_zero,Fin.sum_univ_two,base_dx h]
  change (cos t:ℂ)*cos t+(sin t:ℂ)*sin t=1
  rw [← pow_two,← pow_two,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_add,cos_sq_add_sin_sq,Complex.ofReal_one]

theorem gradient_dx (hf : HasFDerivAt F (differential X Y) z)
    (he : ∀ w, Φ 1 w t = asReal (F w) t) (l : Fin 2) :
    fderiv ℝ (fun w => Φ 1 w t) z (basisVec l) =
      if l=0 then asReal X t else asReal Y t := by
  let L : Wave →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ (t:Angle)
  have hh : (fun w => Φ 1 w t) = L ∘ F := funext he
  rw [hh,(L.hasFDerivAt.comp z hf).fderiv]
  change asReal ((basisVec l 0) • X + (basisVec l 1) • Y) t = _
  fin_cases l <;> simp [basisVec]

theorem energy_one (h : ∀ w, Φ 0 w t = (inner ℝ w (direction t):ℂ))
    (hf : HasFDerivAt F (differential X Y) z) (he : ∀ w, Φ 1 w t = asReal (F w) t) :
    spatialEnergy Φ 1 z t = 2*((cos t:ℂ)*asReal X t+(sin t:ℂ)*asReal Y t) := by
  simp only [spatialEnergy,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
    Nat.sub_self,Fin.sum_univ_two,base_dx h,gradient_dx hf he,if_true,one_ne_zero,if_false]
  change ((cos t:ℂ)*asReal X t+(sin t:ℂ)*asReal Y t)+
    (asReal X t*(cos t:ℂ)+asReal Y t*(sin t:ℂ)) = _
  ring

#print axioms base_dx
#print axioms energy_zero
#print axioms gradient_dx
#print axioms energy_one
end Helmholtz.P1S5Angular
end
