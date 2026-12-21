import InxElimination

/-!
Paper 2350–2358. Decompose the leading multiplier into its η and μ
parts, using only equalities on the admissible band for large N.
The exact N-dependent reciprocal was regularized at small N alone.
-/
noncomputable section
open scoped ContDiff

namespace Helmholtz.Instability.OffAxis
variable {S I : Type*} [AddCommGroup S] [Module ℝ S]
  {p : Jets S I} {J l : ℕ} {u : Family S} {c R : ℝ} {a : ℤ}

def etaMult (hp : Chart p c R) : Action S where
  toFun u N k := scalarAction hp (fun y ↦ y) contDiffOn_id (u N k)
  map_zero' := by
    funext N k
    apply hp.ext
    intro i hi
    rw [action_matches hp (fun y ↦ y) contDiffOn_id _ i hi]
    simp
  map_add' u v := by
    funext N k
    exact scalar_add hp (fun y ↦ y) contDiffOn_id (u N k) (v N k)

def principalPart (hp : Chart p c R) (a : ℤ) (u : Family S) : Family S :=
  (2*(a:ℝ)) • etaMult hp u + (a:ℝ)^2 • scaleSymbol shift u

theorem principal_on_band (hp : Chart p c R) (a : ℤ) (u : Family S) {N : ℕ} {k : ℝ}
    (hs : SafeAt a c N k) : lead hp a u N k = principalPart hp a u N k := by
  classical
  refine hp.ext _ _ ?_
  intro i hi
  have he : p.value i 0 ((etaMult hp u) N k) =
      (p.eta i:ℂ) * p.value i 0 (u N k) :=
    action_matches hp _ contDiffOn_id (u N k) i hi
  rw [jet_rule hp a hs]
  unfold principalPart
  simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,he]
  change _ = _ + (a:ℝ)^2 • p.value i 0 (shift N k • u N k)
  rw [map_smul]
  simp only [divisor,Complex.real_smul]
  push_cast
  ring

theorem eventually_principal (hp : Chart p c R) (hc : 0 < c) (hJ : 0 < J)
    (ha : a ≠ 0) (u : Family S) :
    Negligible p J (lead hp a u - principalPart hp a u) := by
  intro A hA t
  refine ⟨0,largeAt a c,le_rfl,?_⟩
  intro N hn hN k hk i hi j hj
  rw [Pi.sub_apply,Pi.sub_apply,principal_on_band hp a u (safe_band ha hc hJ hN hn hk)]
  simp

def constTimes (d : ℝ) (T : Action S) : Action S :=
  (scaleSymbol (fun _ _ ↦ d)).comp T

theorem constTimes_apply (d : ℝ) (T : Action S) (u : Family S) :
    constTimes d T u = d • T u := rfl

theorem Stable.times {T : Action S} (h : Stable p J T) (d : ℝ) :
    Stable p J (constTimes d T) := by
  intro l s v hv t
  obtain ⟨C,M,hC,hM⟩ := h l s v hv t
  refine ⟨|d| * C,M,by positivity,?_⟩
  intro N hn hN k hk i hi j hj
  rw [constTimes_apply,Pi.smul_apply,Pi.smul_apply,map_smul,norm_smul,
    Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM N hn hN k hk i hi j hj) (abs_nonneg _)

def smallH : Action S := scaleSymbol (fun _ k ↦ k⁻¹)

theorem small_grade (h : Grade p J l 0 u) : Grade p J l 0 (smallH u) := by
  refine scale_grade h ?_
  intro N hN k hk
  obtain ⟨_,hn,hk'⟩ := band_data hN hk
  rw [abs_of_pos (inv_pos.mpr hk')]
  exact mul_le_of_le_one_left (cost_pos hN hk l _).le (inv_le_one_of_one_le₀ hn)

theorem rest_split (a : ℤ) (T U : Action S) (u : Family S) :
    rest (constTimes (2*(a:ℝ)) T) U u =
      (2*(a:ℝ)) • smallH (T u) + restore (smallH (U u)) := by
  funext N k
  change k⁻¹ • ((2*(a:ℝ)) • T u N k) + (k⁻¹ / shift N k) • U u N k =
    (2*(a:ℝ)) • (k⁻¹ • T u N k) + (shift N k)⁻¹ • (k⁻¹ • U u N k)
  rw [smul_comm k⁻¹ (2*(a:ℝ)),div_eq_mul_inv,mul_smul k⁻¹ (shift N k)⁻¹,smul_comm k⁻¹ (shift N k)⁻¹]

#print axioms principal_on_band
#print axioms eventually_principal
#print axioms constTimes_apply
#print axioms Stable.times
#print axioms small_grade
#print axioms rest_split

end Helmholtz.Instability.OffAxis
end
