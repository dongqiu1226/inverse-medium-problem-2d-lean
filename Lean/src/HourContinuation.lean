import HourSmoothing
import WFB0UpperNext
import DeliveryA

/- The §3 mean-error estimate is shared by all media. In the long
   continuation range a polynomial loss from passing through L∞ is
   absorbed in the exponential before fixing the §5 constants. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.Nontrapping Helmholtz.Continuation
open MeasureTheory Metric Helmholtz2D.Radius
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def MeanWindows (S : Set Medium) (F : Forward) : Prop :=
  ∃ C₀ C c : ℝ, 0 ≤ C₀ ∧ 0 < C ∧ 0 < c ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ K : ℝ, 2 ≤ K →
      FourierBallBound (halfBall (mediumProfile a b)) K
        (Data.mean (mismatch F a b) K) (negativeNorm (mediumProfile a b)) C₀ C c

theorem mean_windows_of_branches {S : Set Medium} {F : Forward}
    (h : Original.Sobolev.PhysicalBranches S F 2) : MeanWindows S F := by
  obtain ⟨A,B,T,η,hA,hB,hT,hη,data⟩ := h (1/2) (by norm_num) (by norm_num)
  obtain ⟨C₀,C,c,h₀,hC,hc,ball⟩ :=
    Original.Sobolev.uniform_sobolev_ball (α := 1/2) (K₀ := 2)
      (by norm_num) (by norm_num) (by norm_num) hA hB hT hη
  refine ⟨C₀,C,c,h₀.le,hC,hc,?_⟩
  intro a ha b hb K hK
  obtain ⟨hi,L,R,U,V,left,right,hu,hv,hm,sol⟩ := data a ha b hb K hK
  have eq : Data.mean (mismatch F a b) K =
      bandMean (mismatch F a b) (1/2*K) K := by
    unfold Data.mean Data.band bandMean
    rw [show (1:ℝ)/2*K = K/2 by ring,show K-K/2 = K/2 by ring,div_eq_mul_inv _ (K/2),
      inv_div,mul_comm]
  rw [eq]
  exact ball K a b F L R U V hK hi left right hu hv hm sol

theorem negative_energy (u v : Medium) :
    negativeNorm (mediumProfile u v) ≤ energyError u v := by
  obtain ⟨hi,he⟩ := medium_plancherel u v
  have hi' := negative_integrable (profile_continuous u v) hi
  have hpos : 0 ≤ energyError u v := norm_nonneg _
  apply (Real.sqrt_le_iff).2
  refine ⟨hpos,?_⟩
  rw [he]
  exact integral_mono hi' hi (fun x => mul_le_of_le_one_left (sq_nonneg _)
    (inv_le_one_of_one_le₀ (weight_bounds x).1))

theorem low_half (u v : Medium) {R : ℝ} (hr : 0 < R) :
    lowCost u v R ≤ turn⁻¹ * (2*R * Real.sqrt Real.pi * halfBall (mediumProfile u v) (2*R)) := by
  let f := mediumProfile u v
  have hf := profile_continuous u v
  have hp : 0 < 2*R := by positivity
  have hn : ∀ x, 0 ≤ halfEnergy f x :=
    fun x => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hi := halfEnergy_integrable f hf (2*R)
  have hb : (∫ x in ball (0:ℂ) (2*R), density f x) ≤ halfBall f (2*R)^2 := by
    rw [halfBall,Real.sq_sqrt (integral_nonneg hn)]
    refine le_trans ?_ (setIntegral_mono_set hi (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ hx => ball_subset_closedBall hx))
    exact integral_mono ((density_integrable hf _).mono_set ball_subset_closedBall).integrable
      (hi.mono_set ball_subset_closedBall).integrable
      (fun x => le_mul_of_one_le_left (sq_nonneg _) (weight_bounds x).1)
  refine mul_le_mul_of_nonneg_left ?_ (by unfold turn; positivity)
  have hpos : 0 ≤ halfBall (mediumProfile u v) (2*R) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (integral_nonneg fun _ => norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le]
  exact (disk_cauchy hf hp ball_subset_closedBall).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

theorem absorb_linear {Q s : ℝ} (hq : 0 < Q) (hs : 0 < s) :
    Q * Real.exp (-(s*Q)) ≤ (2/s) * Real.exp (-(s/2*Q)) := by
  have h : Q ≤ 2/s * Real.exp (s/2*Q) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    linarith [Real.add_one_le_exp (s/2*Q)]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show s/2*Q + -(s*Q) = -(s/2*Q) by ring]

theorem small_ball {S : Set Medium} {l : ℕ} {β ε : ℝ} {F : Forward} (he : 0 ≤ ε)
    (hS : S ⊆ regular l β ε) (w : MeanWindows S F) :
    ∃ B d s A : ℝ, 1 < B ∧ 0 < d ∧ 0 < s ∧ 0 < A ∧
      ∀ u ∈ S, ∀ v ∈ S,
        ∀ K δ : ℝ, 2 ≤ K → 0 < δ → onMean F K δ u v →
          B*K ≤ effectiveRadius K δ →
          halfBall (mediumProfile u v) (2*d*effectiveRadius K δ) ≤
            A * Real.exp (-(s*effectiveRadius K δ)) := by
  obtain ⟨C₀,C,c,h₀,hC,hc,h⟩ := w
  have hp := supportCost_pos
  obtain ⟨B,d,s,A,hB,hd,hs,hA,g⟩ := corollary_small (by norm_num : (0:ℝ) < 2)
    h₀ hC hc (by positivity : 0 ≤ supportCost * (2*ε))
  refine ⟨B,d,s,A,hB,hd,hs,hA,?_⟩
  intro u hu v hv K δ hK hδ hm hQ
  exact g K δ _ _ _ hK hδ hm ((negative_energy u v).trans (regular_energy_bound (hS hu) (hS hv)))
    (fun _ _ _ hrs => halfBall_mono (profile_continuous u v) hrs) (h u hu v hv K hK) hQ

def lowFactor (l : ℕ) (d s A : ℝ) :=
  2^(l+1) * turn⁻¹ * (2*d) * Real.sqrt Real.pi * A * (2/s)

theorem low_decay {u v : Medium} {Q d s A : ℝ}
    (hq : 0 < Q) (hd : 0 < d) (hs : 0 < s) (hA : 0 < A)
    (h : halfBall (mediumProfile u v) (2*d*Q) ≤ A * Real.exp (-(s*Q))) (l : ℕ) :
    2^(l+1) * lowCost u v (d*Q) ≤ lowFactor l d s A * Real.exp (-(s/2*Q)) := by
  have ht : 0 < turn := by unfold turn; positivity
  rw [mul_assoc 2 d] at h
  refine (mul_le_mul_of_nonneg_left (low_half u v (mul_pos hd hq))
    (by positivity : 0 ≤ (2:ℝ)^(l+1))).trans ?_
  calc
    _ ≤ 2^(l+1) * (turn⁻¹ * (2*(d*Q) * Real.sqrt Real.pi * (A * Real.exp (-(s*Q))))) := by
      gcongr
    _ = (2^(l+1) * turn⁻¹ * (2*d) * Real.sqrt Real.pi * A) *
        (Q * Real.exp (-(s*Q))) := by ring
    _ ≤ _ := by
      unfold lowFactor
      rw [mul_assoc _ (2/s)]
      exact mul_le_mul_of_nonneg_left (absorb_linear hq hs) (by positivity)

end Helmholtz.Simple.Diff
end
