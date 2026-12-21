import WFB3FinishPrior
import Helmholtz.Uniqueness

/-!
main.tex 193–201, 2035–2045. Class C. The lower bound in Lemma 5.8
precludes any improvement of the exponent of Q in the L² estimate,
even on a fixed window. The linear term in the estimate is retained.
All pairs belong to the same class on which the upper estimate holds.
-/
noncomputable section
namespace Helmholtz.Main
open Set Filter
open scoped Topology
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Optimality.AngularParity.Disk.LogTail (AxisPlancherel)
open Helmholtz2D.Radius

variable {F : Forward} {H : Radial.Profile} {S : Set Medium} {s K δ : ℝ}

theorem radius_le_sum (hk : 0 < K) (hd : 0 < δ) :
    radius K δ ≤ K + logBudget δ := by
  have hl : 0 ≤ logBudget δ := zero_le_one.trans (budget_one hd)
  exact add_le_add le_rfl (div_le_self hl (denom_one hk hl))

/-- At large radii in the range K ≤ L, the noise is dominated by
any prescribed negative power. The threshold is independent of K. -/
theorem deep_noise (hs : 0 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ K δ : ℝ, 0 < K → 0 < δ → δ ≤ 1 →
      K ≤ logBudget δ → A ≤ radius K δ → δ ≤ (radius K δ)^(-s) := by
  let t := s+1
  have ht : 0 < t := by dsimp [t]; linarith
  let B := (2*t)^t
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨B*(Real.exp 1+1),by positivity,?_⟩
  intro K δ hk hd hu hl ha
  let L := logBudget δ
  let Q := radius K δ
  have hq : 0 < Q := hk.trans_le (radius_ge hk hd)
  have hm : Q ≤ 2*L := by
    change K ≤ L at hl
    have hh : Q ≤ K+L := radius_le_sum hk hd
    linarith
  have h₁ : Q ≤ 2*t*Real.exp (L/t) := by
    have he : L/t ≤ Real.exp (L/t) := by linarith [Real.add_one_le_exp (L/t)]
    have hh := (div_le_iff₀ ht).mp he
    linarith
  have h₂ : Q^t ≤ B*Real.exp L := by
    apply (Real.rpow_le_rpow hq.le h₁ ht.le).trans_eq
    rw [Real.mul_rpow (by positivity : 0 ≤ 2*t) (Real.exp_pos _).le,
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,div_mul_cancel₀ _ ht.ne']
  have h₃ : δ*Real.exp L ≤ Real.exp 1+1 := by
    dsimp only [L,logBudget]
    rw [Real.exp_log (by positivity : 0 < Real.exp 1+1/δ),mul_add,mul_one_div,
      div_self hd.ne']
    exact add_le_add (mul_le_of_le_one_left (Real.exp_pos 1).le hu) le_rfl
  have hc : δ*Q^s*Q ≤ 1*Q := calc
    δ*Q^s*Q = δ*Q^t := by rw [mul_assoc,show t = s+1 from rfl,Real.rpow_add hq,Real.rpow_one]
    _ ≤ δ*(B*Real.exp L) := mul_le_mul_of_nonneg_left h₂ hd.le
    _ = B*(δ*Real.exp L) := by ring
    _ ≤ B*(Real.exp 1+1) := mul_le_mul_of_nonneg_left h₃ hB.le
    _ ≤ 1*Q := by rw [one_mul]; exact ha
  change δ ≤ Q^(-s)
  rw [Real.rpow_neg hq.le,← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hq s)]
  exact le_of_mul_le_mul_right hc hq

theorem fixed_band_noise (hk : 0 < K) (hs : 0 < s) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ (radius K δ)^(-s) := by
  obtain ⟨A,_,h⟩ := deep_noise hs
  have ht := Helmholtz.Uniqueness.radius_limit hk
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    ht.eventually (eventually_ge_atTop A),ht.eventually (eventually_ge_atTop (2*K))]
    with δ hd hu hA hK
  exact h K δ hk hd (le_of_lt hu) (by linarith [radius_le_sum hk hd]) hA

def Unimprovable (S : Set Medium) (F : Forward) (s : ℝ) :=
  ∀ k₀ K₀ K : ℝ, 0 < k₀ → k₀ < K₀ → K₀ ≤ K →
    ∀ t C : ℝ, s < t → 0 ≤ C → ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ onSet F (Icc k₀ K) δ u v ∧
        maximum (mismatch F u v) (Icc k₀ K) ≤ δ ∧
        C*(δ+(radius K δ)^(-t)) < energyError u v

theorem FullTail.unimprovable (h : FullTail S F s) (hs : 0 < s) :
    Unimprovable S F s := by
  intro k₀ K₀ K hk₀ hh hK t C ht hC
  obtain ⟨c,hc,hp⟩ := h k₀ K₀ hk₀ hh
  have hk := (hk₀.trans hh).trans_le hK
  have hlim : Tendsto (fun δ => (2*C)*(radius K δ)^(-(t-s))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      (Helmholtz.Uniqueness.error_vanishes hk (sub_pos.mpr ht)).const_mul (2*C)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    fixed_band_noise hk (hs.trans ht),hlim.eventually (gt_mem_nhds hc)] with δ hd hu he hsmall
  obtain ⟨u,hu',v,hv,hd',hmax,hgap⟩ := hp K hK δ hd (le_of_lt hu)
  have hq := hk.trans_le (radius_ge hk hd)
  have hz : 0 < energyError u v :=
    (mul_pos hc (Real.rpow_pos_of_pos hq _)).trans_le hgap
  refine ⟨u,hu',v,hv,?_,hd',hmax,?_⟩
  · rintro rfl
    simp [energyError] at hz
  calc
    C*(δ+(radius K δ)^(-t)) ≤ C*((radius K δ)^(-t)+(radius K δ)^(-t)) :=
      mul_le_mul_of_nonneg_left (add_le_add he le_rfl) hC
    _ = (2*C)*(radius K δ)^(-(t-s))*(radius K δ)^(-s) := by
      rw [mul_assoc (2*C),← Real.rpow_add hq,show -(t-s)+ -s = -t by ring]
      ring
    _ < c*(radius K δ)^(-s) :=
      mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hq _)
    _ ≤ energyError u v := hgap

theorem Paper.no_better_tail (p : Paper F) (c : ClassicalFacts H) (hp : AxisPlancherel) :
    (PaperRates (AngularClass 2) F 2 (4/5) 2 ∧ Unimprovable (AngularClass 2) F 2) ∧
    (PaperRates (AngularClass (5/2)) F (5/2) (3/4) (3/2) ∧
      Unimprovable (AngularClass (5/2)) F (5/2)) := by
  obtain ⟨⟨a,b⟩,⟨d,e⟩⟩ := p.sharp_tails c hp
  exact ⟨⟨a,b.unimprovable (by norm_num)⟩,⟨d,e.unimprovable (by norm_num)⟩⟩

#print axioms radius_le_sum
#print axioms deep_noise
#print axioms fixed_band_noise
#print axioms FullTail.unimprovable
#print axioms Paper.no_better_tail
end Helmholtz.Main
end
