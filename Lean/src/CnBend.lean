import CnLoopDefect

/-!
Appendix A, lines 2705–2724. Lower bound for the integral of the absolute forcing, uniform in a first-derivative neighborhood. The short-period and long-period alternatives use different facts about geodesics.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace

def Loss (m : Fn) (R δ : ℝ) :=
  ∀ (P : ℝ) (X p F : ℝ → Plane), Loop m R P X p F →
    δ ≤ ∫ s in (0:ℝ)..P, ‖F s‖

variable {m n : Fn} {C D R ε : ℝ}

theorem jet_bounds (hm : Bounds m C) (hε : ε ≤ 1/(2*C))
    (h : C1Close n m ε) : Bounds n (2*C) := by
  have hC := hm.cp
  have he (x : Plane) := hm.neighbour hε (h x)
  refine ⟨by linarith [hm.one],fun x ↦ (he x).1,fun x ↦ (he x).2.2,fun x ↦ (he x).2.1,?_⟩
  intro x
  have h₀ : 1/(2*C) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*C)).mpr (by linarith [hm.one])
  have ht := triangle_norm (fderiv ℝ n x) (fderiv ℝ m x) 0
  rw [sub_zero,sub_zero] at ht
  linarith [(h x).2,hm.grad x,hm.one]

def toleranceAt (C : ℝ) (i : ℕ) := min (1/(2*C)/2) (1/((i:ℝ)+1))

theorem tol_pos (hC : 0 < C) (i : ℕ) : 0 < toleranceAt C i := by
  unfold toleranceAt
  positivity

theorem tol_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, toleranceAt C i < ε := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/ε))] with i hi
  have hu : 1/ε < (i:ℝ)+1 := by linarith
  have hv := (div_lt_iff₀ hε).mp hu
  exact (min_le_right _ _).trans_lt ((div_lt_iff₀ (by positivity : 0 < (i:ℝ)+1)).mpr
    (by simpa only [mul_comm] using hv))

theorem bend_gap (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (hl : leaves m R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : Fn) (D : ℝ), Coefficient n D → C1Close n m δ →
      Loss n R δ := by
  have hC := hm.cp
  by_contra! hh
  have bad (i : ℕ) : ∃ (n : Fn) (D P : ℝ) (X p F : ℝ → Plane),
      Coefficient n D ∧ C1Close n m (toleranceAt C i) ∧ Loop n R P X p F ∧
        (∫ s in (0:ℝ)..P, ‖F s‖) < toleranceAt C i := by
    obtain ⟨n,D,hD,hn,hb⟩ := hh _ (tol_pos hC i)
    unfold Loss at hb
    push_neg at hb
    obtain ⟨P,X,p,F,hg,he⟩ := hb
    exact ⟨n,D,P,X,p,F,hD,hn,hg,he⟩
  choose M D P X p F h using bad
  have hD (i : ℕ) := (h i).1
  have g (i : ℕ) := (h i).2.2.1
  have hε (i : ℕ) := (h i).2.2.2
  have htol (i : ℕ) : toleranceAt C i ≤ 1/(2*C)/2 := min_le_left _ _
  have hb (i : ℕ) : Bounds (M i) (2*C) :=
    jet_bounds hm ((htol i).trans (half_le_self (by positivity))) (h i).2.1
  have hP (i : ℕ) := positive_period (hb i) (hD i) (g i) ((hε i).trans_le (htol i))
  have he : Tendsto (fun i ↦ ∫ s in (0:ℝ)..P i, ‖F i s‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [tol_small C hη] with i hi
    have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) (g i).period.le
      (fun s ↦ norm_nonneg (F i s))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
    exact (hε i).trans hi
  have hc : convergesC1 M m := by
    intro η hη
    filter_upwards [tol_small C hη] with i hi
    intro x
    exact ⟨((h i).2.1 x).1.trans hi.le,((h i).2.1 x).2.trans hi.le⟩
  exact excludes_bounded (loop_defect hb hD g hP he) hm hd hc
    (fun i ↦ by simpa only [shell,path,one_mul] using (g i).shell 0) hl
    (fun i t ↦ (g i).bounded t)

#print axioms jet_bounds
#print axioms tol_pos
#print axioms tol_small
#print axioms bend_gap

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
