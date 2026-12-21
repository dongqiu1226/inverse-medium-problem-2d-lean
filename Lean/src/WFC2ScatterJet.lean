import WFC2Resolvent

/-! TeX 2286–2296, 2586–2594, C. A fixed order bound for every
derivative of the same scattering operator. No growth estimate for the
scattering operator is assumed. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real ComplexConjugate Topology
namespace Helmholtz.Instability.P1HS
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace GeneratorScales
namespace Cone
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def scatterCost (m : ℕ) (C : ℝ) := C * (2^m * (C * fieldCost m C))

variable {ι : Type} (basis : HilbertBasis ι ℂ (Waves arc))
    (M : Model ℂ) (N k : ℝ) (F : DiskOp)

set_option maxHeartbeats 1800000 in
theorem stationary_jet {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (b : HilbertBasis ι ℂ X) (G : ℝ → Act Y) (Q L : Act Y) (U : Columns ι Y)
    {k C : ℝ} {O : Set ℝ} (hC : 1 ≤ C) (hk : 1 ≤ k) (ho : IsOpen O) (hz : 0 ∈ O)
    (hg : ∀ t ∈ O, ∀ s ∈ O, ∀ y, G s y - G t y = (s-t) • G t (Q (G s y)))
    (hQ : ‖Q‖ ≤ C) (hL : ‖L + (0:ℝ) • Q‖ ≤ C) (hR : ‖G 0‖ ≤ C*k)
    (hu : ‖U‖ ≤ C) (m : ℕ) :
    Jet O 0 m k (1 + scatterCost m C * k^3) (fun t =>
      (1 : Act X) + ((k:ℂ)^2*gamma) • ((includeHS b U)† ∘L
        ((L+t • Q) ∘L includeHS b (columnTotal b G Q L U t)))) := by
  have hq := (realAction_bound b Q).trans hQ
  have hl : ‖realAction b L + (0:ℝ) • realAction b Q‖ ≤ C := by
    rw [action_affine]
    exact (realAction_bound b _).trans hL
  have ht := total_jet (m:=m) (fun t => realAction b (G t))
    (realAction b Q) (realAction b L) U hC hk ho hz
    (lift_res b G Q hg)
    ((realAction_bound b _).trans hR) hq hl hu
  have hsrc := apply_jet ho hz (affine_jet hq hl hk ho hz) ht
  obtain ⟨pair,hpair,_,hcontr⟩ := normalized (Y:=Y) b
  let T := (k^2:ℝ) • ((includeHS (Y:=X) b).comp (pair U))
  have hpos := zero_lt_one.trans_le hC
  have hT (w : Columns ι Y) : ‖T w‖ ≤ (k^2*C)*‖w‖ := by
    rw [mul_assoc]
    change ‖(k^2:ℝ) • includeHS b (pair U w)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((inclusion_bound b _).trans
      ((hcontr U _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))) (sq_nonneg _)
  have hj := hsrc.linear ho hz T (by positivity : 0 ≤ k^2*C) hT
  have hk' := zero_lt_one.trans_le hk
  have hone : ‖(1 : Act X)‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro x
    exact (one_mul ‖x‖).symm.le
  have h := (constant_jet _ hone hk'.le).add hj ho hz
  rw [show k^2*C*(2^m*(C*(fieldCost m C*k))) = scatterCost m C*k^3 by
    unfold scatterCost;ring] at h
  apply h.congr ho hz
  intro t _
  change _ = 1 + (k^2:ℝ) • includeHS b
    (pair U ((realAction b L + t • realAction b Q) (columnTotal b G Q L U t)))
  erw [hpair,action_affine]
  have hw (w : Columns ι Y) :
      includeHS b (realAction b (L+t • Q) w) = (L+t • Q) ∘L includeHS b w :=
    action_eq b _ _
  erw [hw,← Complex.coe_smul (k^2:ℝ),Complex.ofReal_pow,← mul_smul]

set_option maxHeartbeats 2000000 in
theorem scatter_jet {C : ℝ} (hC : 1 ≤ C) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hd : GPSDirect k⁻¹ F) (hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u))
    (hQ : ‖waveOp area coordinates M N‖ ≤ C)
    (hL : ‖physicalV M N 0‖ ≤ C) (hR : ‖mediumGreen M N F 0‖ ≤ C*k)
    (U : Columns ι (Waves area)) (hU : includeHS basis U = incident area coordinates k)
    (hu : ‖U‖ ≤ C) (m : ℕ) :
    Jet (opened N) 0 m k (1 + scatterCost m C * k^3) (scatter M N k⁻¹ F) := by
  let G := mediumGreen M N F
  let L := baseOp area coordinates M
  let Q := waveOp area coordinates M N
  have hn := zero_lt_one.trans_le hN
  have hz := opened_mem N 0 hN (by rw [abs_zero]; positivity)
  have ho := opened_open N
  have h := stationary_jet basis G Q L U hC hk ho hz
    (physical_resolvent M N k F hk hd hv) hQ hL hR hu m
  apply h.congr ho hz
  intro t _
  rw [scatter,inv_inv,stationary,hU]
  have hw : includeHS basis (columnTotal basis G Q L U t) =
      incident area coordinates k + G t ∘L (physicalV M N t ∘L incident area coordinates k) := by
    apply ContinuousLinearMap.ext
    intro g
    rw [total_formula area coordinates basis hU]
    rfl
  rw [hw]
  rfl

#print axioms stationary_jet
#print axioms scatterCost
#print axioms scatter_jet
end Cone
end Helmholtz.Instability.P1HS