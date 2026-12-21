import HourALow

/-!
Section 4, equations (dv), (elliptichigh), (auxblock). Compare the data
of the admissible low-pass test to the data of the full contrast on
the actual circle product. All angular variables carry Lebesgue measure.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Paper.SmoothRows (RowFamily)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open scoped ComplexConjugate

def masked (γ : Plane → ℝ) (r : RowFamily) : RowFamily := fun x => γ x • r x
def squareMask (γ : Plane → ℝ) (x : Plane) : ℂ := ((γ x * γ x : ℝ):ℂ)

/-- The two low rows belong to U₁ᴸ and U₂ᴸ. Bounds on the high rows
refer only to individual angular columns. -/
def FieldSplit (γ : Plane → ℝ) (h B D M : ℝ) (r s : RowFamily) : Prop :=
  rowControl r D ∧ rowControl s D ∧
    ∃ p q : RowFamily, LowRows p h B ∧ LowRows q h B ∧
      SmoothRows p h D ∧ SmoothRows (masked γ s) h D ∧
      HighRows (masked γ r - p) h M ∧ HighRows (masked γ s - q) h M ∧
      ∀ x, ‖q x‖ ≤ D

variable {e : ℕ → CircleL2} {r s : RowFamily} {γ : Plane → ℝ} {h B D M : ℝ}
  {x y : Data.Medium} {v : Signal} {L : ℝ → LongChain.Op} {β : Plane → ℂ}

theorem split_rowTest (γ : Plane → ℝ) (r s p q : RowFamily) (z : TwoAngles)
    (a : Plane) :
    rowTest false z (masked γ r) (masked γ s) a =
      rowTest false z p q a +
        (rowTest false z (masked γ r - p) (masked γ s) a +
        rowTest true z (masked γ s - q) p a) := by
  have he := pair_difference (masked γ r a) (masked γ s a) (p a) (q a)
  simp only [rowTest,orderedTensor,Pi.sub_apply,Bool.false_eq_true,if_false,if_true]
  rw [← inner_add_right,← he,inner_sub_right]
  ring

theorem masked_pair (γ : Plane → ℝ) (r s : RowFamily) (z : TwoAngles) (a : Plane) :
    rowTest false z (masked γ r) (masked γ s) a =
      squareMask γ a * rowTest false z r s a := by
  unfold rowTest masked squareMask
  have hs (v : CircleL2) : γ a • v = (γ a:ℂ) • v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (γ a) v,Lp.coeFn_smul (γ a:ℂ) v] with y hy hw
    rw [hy,hw,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [hs,hs,weighted_tensor,ordered_smul,inner_smul_right,
    inner_smul_right,Complex.ofReal_mul,mul_assoc]

theorem tested_contrast (hr : rowControl r D) (hs : boundedRow s) (z : TwoAngles)
    {u : Signal} (hv : realTest v)
    (he : ∀ᵐ a ∂(volume : Measure Plane), (contrast x y-v) a = squareMask γ a * u a)
    {g : Signal} (hg : (g : Plane → ℂ) =ᵐ[volume] rowTest false z (masked γ r) (masked γ s)) :
    conj (inner ℂ z (interaction r s (contrast x y) - interaction r s v)) =
      (turn:ℂ)⁻¹ * inner ℂ g u := by
  have hsub : interaction r s (contrast x y) - interaction r s v =
      interaction r s (contrast x y-v) := by
    unfold interaction
    rw [← integral_sub (controlled_product hr hs _) (controlled_product hr hs _)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (contrast x y) v] with a ha
    rw [ha,Pi.sub_apply,sub_smul]
  have htest := ((innerSL ℂ z).restrictScalars ℝ).integral_comp_comm
    (controlled_product hr hs (contrast x y-v))
  symm at htest
  change inner ℂ z (interaction r s (contrast x y-v)) =
    ∫ a, inner ℂ z ((contrast x y-v) a • angularPair (r a) (s a)) at htest
  rw [hsub,htest,← integral_conj,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he,hg,hv.2.1,difference_ae x y,Lp.coeFn_sub (contrast x y) v]
    with a ha hga hva hxa hsa
  have hreal : conj ((contrast x y-v) a) = (contrast x y-v) a := by
    rw [hsa,Pi.sub_apply,← hxa,map_sub]
    have hv' : conj (v a) = v a := by apply Complex.ext <;> simp [hva]
    rw [hv']
    exact congrArg (fun c => c - v a) (Complex.conj_ofReal _)
  have hγ : conj (squareMask γ a) = squareMask γ a := Complex.conj_ofReal _
  rw [inner_smul_right,map_mul,hreal,ha,hga,masked_pair,angularPair,inner_smul_right,
    map_mul,map_inv₀,Complex.conj_ofReal]
  change squareMask γ a * u a *
      (((turn:ℂ)⁻¹) * conj (rowTest false z r s a)) =
      (turn:ℂ)⁻¹ * (u a * conj (squareMask γ a * rowTest false z r s a))
  rw [map_mul,hγ]
  ring

theorem split_signals (he : circleBasis e) (hh : 0 < h) (hm : 0 ≤ M)
    (fields : FieldSplit γ h B D M r s) (z : TwoAngles) :
    ∃ low high : Signal,
      ((low+high : Signal) : Plane → ℂ) =ᵐ[volume] rowTest false z (masked γ r) (masked γ s) ∧
      (∀ᵐ ξ ∂(volume : Measure Plane), 4*B < ‖h • ξ‖ → ang low ξ = 0) ∧
      ScaledL2 high h (4*D*M*‖z‖) := by
  obtain ⟨_,_,p,q,hp,hq,hp',hs',h₁,h₂,hq'⟩ := fields
  obtain ⟨low,hl,hl'⟩ := low_rowTest_signal hh hp hq hq' z
  obtain ⟨a,ha,ha'⟩ := rowTest_scaled he h₁ hm hs' false z
  obtain ⟨b,hb,hb'⟩ := rowTest_scaled he h₂ hm hp' true z
  refine ⟨low,a+b,?_,hl',?_⟩
  · filter_upwards [hl,ha,hb,Lp.coeFn_add a b,Lp.coeFn_add low (a+b)]
      with t ht h₁' h₂' h₃' h₄'
    rw [h₄',Pi.add_apply,h₃',Pi.add_apply,ht,h₁',h₂',split_rowTest γ r s p q]
  · rw [show 4*D*M*‖z‖ = 2*(D*M*‖z‖)+2*(D*M*‖z‖) by ring]
    exact scaledL2_add ha' hb'

/-- This step applies the negative-order dual estimate to the actual
sum of the two mixed products. The 4B and 5B cutoffs are independent
of the observation interval. -/
theorem tested_gain (he : circleBasis e) (hh : 0 < h) (hu : h ≤ 1)
    (hm : 0 ≤ M) (hb : 0 < B) (hd : 0 ≤ D)
    (fields : FieldSplit γ h B D M r s)
    (hl : LongChain.SymbolOf L β) (hc : Continuous β)
    (hβ : ∀ ξ, ‖1-β ξ‖ ≤ 1) (flat : ∀ ξ, ‖ξ‖ ≤ 5*B → β ξ = 1)
    (hone : ∀ a : Plane, ‖a‖ ≤ 1 → squareMask γ a = 1)
    (hv : realTest v)
    (hdef : ∀ᵐ a ∂(volume : Measure Plane), v a = squareMask γ a * L h (contrast x y) a)
    (z : TwoAngles) :
    ‖inner ℂ z (interaction r s (contrast x y) - interaction r s v)‖ ≤
      turn⁻¹ * ((12*D*M*‖z‖/Real.sqrt h) * negativeNorm (mediumProfile x y)) := by
  obtain ⟨low,high,hpair,hlow,hhigh⟩ := split_signals he hh hm fields z
  have hr := remainder_identity _ hone x y _ v hdef
  have hz := tested_contrast fields.1 fields.2.1.1 z hv hr hpair
  have hzero : inner ℂ low (contrast x y - L h (contrast x y)) = 0 := by
    apply low_pair_zero hl hh
    filter_upwards [hlow] with ξ hξ
    exact (le_or_gt ‖h • ξ‖ (4*B)).imp (fun ht => flat _ (by linarith)) hξ
  rw [inner_add_left,hzero,zero_add] at hz
  obtain ⟨hi,ht⟩ := scaled_energy hhigh hc hβ
  let T := 12*D*M*‖z‖/Real.sqrt h
  have hT : 0 ≤ T := by unfold T; positivity
  have heq : (3*(4*D*M*‖z‖))^2 = h*T^2 := by
    unfold T
    rw [div_pow,Real.sq_sqrt hh.le]
    field_simp <;> ring
  obtain ⟨g,q,hg,hq,hq'⟩ := realize_weights hc hh hu high hT hi (ht.trans_eq heq)
  have hbound := scaled_pair_control hh hu hg hq hq'
  rw [← Complex.norm_conj,hz,norm_mul,norm_inv,Complex.norm_of_nonneg turn_pos.le]
  exact mul_le_mul_of_nonneg_left ((weighted_pair hl hh x y high g hg).trans
    (mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _))) (inv_nonneg.mpr turn_pos.le)

def gainCost (D A b : ℝ) := turn⁻¹ * 12 * D * A * b^(3/2:ℝ)

theorem observation_gain {k μ A b : ℝ}
    (he : circleBasis e) (hh : 0 < h) (hu : h ≤ 1) (hk : 0 ≤ k) (hwin : h*k ≤ b)
    (ha : 0 ≤ A) (hb : 0 < B) (hd : 0 ≤ D)
    (fields : FieldSplit γ h B D (A*h^(2+μ)) r s)
    (hl : LongChain.SymbolOf L β) (hc : Continuous β)
    (hβ : ∀ ξ, ‖1-β ξ‖ ≤ 1) (flat : ∀ ξ, ‖ξ‖ ≤ 5*B → β ξ = 1)
    (hone : ∀ a : Plane, ‖a‖ ≤ 1 → squareMask γ a = 1)
    (hv : realTest v)
    (hdef : ∀ᵐ a ∂(volume : Measure Plane), v a = squareMask γ a * L h (contrast x y) a) :
    k^(3/2:ℝ) * ‖interaction r s (contrast x y) - interaction r s v‖ ≤
      gainCost D A b * h^μ * negativeNorm (mediumProfile x y) := by
  let z := interaction r s (contrast x y) - interaction r s v
  let Y := negativeNorm (mediumProfile x y)
  have hy : 0 ≤ Y := Real.sqrt_nonneg _
  have hb' := (mul_nonneg hh.le hk).trans hwin
  have ht := turn_pos
  by_cases hz : z = 0
  · change k^(3/2:ℝ)*‖z‖ ≤ _
    rw [hz,norm_zero,mul_zero]
    change 0 ≤ gainCost D A b*h^μ*Y
    unfold gainCost
    positivity
  have hp := norm_pos_iff.mpr hz
  have hh' : h^((2:ℝ)+μ) / Real.sqrt h = h^(3/2:ℝ)*h^μ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_sub hh,← Real.rpow_add hh]
    congr 1
    ring
  have htest := tested_gain he hh hu (by positivity) hb hd fields hl hc hβ flat hone hv hdef z
  change ‖inner ℂ z z‖ ≤ turn⁻¹ * ((12*D*(A*h^(2+μ))*‖z‖/Real.sqrt h)*Y) at htest
  have hself : ‖inner ℂ z z‖ = ‖z‖^2 := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hself] at htest
  change k^(3/2:ℝ)*‖z‖ ≤ gainCost D A b*h^μ*Y
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = k^(3/2:ℝ)*‖z‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htest (by positivity : 0 ≤ k^(3/2:ℝ))
    _ = turn⁻¹*12*D*A*(h*k)^(3/2:ℝ)*h^μ*Y*‖z‖ := by
      rw [Real.mul_rpow hh.le hk]
      calc
        _ = turn⁻¹*12*D*A*(h^(2+μ)/Real.sqrt h)*k^(3/2:ℝ)*Y*‖z‖ := by ring
        _ = _ := by rw [hh']; ring
    _ ≤ _ := by
      unfold gainCost
      have hmono := Real.rpow_le_rpow (mul_nonneg hh.le hk) hwin
        (by norm_num : (0:ℝ) ≤ 3/2)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono
          (by positivity)) (by positivity)) hy) hp.le

end Helmholtz.Nontrapping.ShellGain
end
