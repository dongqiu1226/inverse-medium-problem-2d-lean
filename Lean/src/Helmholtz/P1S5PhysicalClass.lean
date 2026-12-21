import Helmholtz.P1S5PhysicalScale

/-!
Class C. Lemma 5.9, source/main.tex 243–246, 2084–2093, 3118–3129.
Use the sum of all operator norm suprema and the top Hölder seminorm.
The two low-order contrast representatives are actual L² and L∞
functions and the C² quantity is a sum of three uniform norms.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.Concentration Helmholtz.P1Stretch Set Metric Filter MeasureTheory
open scoped Topology ENNReal ContDiff
set_option maxHeartbeats 1300000


open Helmholtz.Data (Medium)

def smallClass (l : ℕ) (β ε : ℝ) : Set Medium :=
  {u | let f := fun z => u.n z - 1
       tsupport f ⊆ closedBall 0 (1/2) ∧ ContDiff ℝ l f ∧
       ∃ B : ℕ → ℝ, ∃ D : ℝ, 0 ≤ D ∧ (∑ j ∈ Finset.range (l+1), B j) + D ≤ ε ∧
         (∀ j ≤ l, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ B j) ∧
         ∀ x y, ‖iteratedFDeriv ℝ l f x - iteratedFDeriv ℝ l f y‖ ≤ D * ‖x-y‖^β}

def uniformJet (n : Plane → ℝ) (j : ℕ) :=
  sSup (Set.range (fun z => ‖iteratedFDeriv ℝ j (fun y => n y - 1) z‖))

def twoSize (u : Medium) := ∑ j ∈ Finset.range 3, uniformJet u.n j

variable {f n : Plane → ℝ} {l : ℕ} {β ε A h : ℝ}

theorem bundle (hc : Continuous n) (hp : ∀ z, 0 < n z)
    (hs : tsupport (fun z => n z - 1) ⊆ closedBall 0 (1/2)) :
    ∃ u : Medium, u.n = n := by
  have hk : HasCompactSupport (fun z => n z - 1) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have hd : Continuous (fun z => n z - 1) := hc.sub continuous_const
  have h₂ : MemLp (fun z => n z - 1) 2 volume := hd.memLp_of_hasCompactSupport hk
  have hInf : MemLp (fun z => n z - 1) ⊤ volume := hd.memLp_of_hasCompactSupport hk
  refine ⟨⟨n,hc,hp,?_,h₂.toLp _,hInf.toLp _,h₂.coeFn_toLp,hInf.coeFn_toLp⟩,rfl⟩
  intro z hz
  by_contra he
  have he' := hs (show z ∈ tsupport (fun z => n z - 1) from subset_closure (sub_ne_zero.mpr he))
  rw [mem_closedBall,dist_zero_right] at he'
  linarith

theorem scaled.positive (hf : scaled (fun z => n z - 1) (l+1) A h ((l:ℝ)+β))
    (hA : 0 ≤ A) (hA' : A ≤ 1/2) (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 < β) :
    ∀ z, 0 < n z := by
  intro z
  have ht := hf.low_order hA hh hh' hb 0 (by omega) z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at ht
  linarith [(abs_le.mp ht).1]

theorem scaled.two_bound {u : Medium}
    (hf : scaled (fun z => u.n z - 1) (l+1) A h ((l:ℝ)+β))
    (hA : 0 ≤ A) (hh : 0 < h) (hh' : h ≤ 1) (hl : 2 ≤ l) :
    twoSize u ≤ 3*A*h^((l:ℝ)+β-2) := by
  have he (j : ℕ) (hj : j ∈ Finset.range 3) :
      uniformJet u.n j ≤ A*h^((l:ℝ)+β-2) := by
    have hj' : j ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    exact (hf.2 j (by omega) z).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh hh'
        (sub_le_sub_left (by exact_mod_cast hj') _)) hA)
  refine (Finset.sum_le_sum he).trans_eq ?_
  simp
  ring

theorem scaled.medium (hf : scaled (fun z => n z - 1) (l+1) A h ((l:ℝ)+β))
    (hs : tsupport (fun z => n z - 1) ⊆ closedBall 0 (1/2))
    (hA : 0 ≤ A) (hA' : A ≤ 1/2) (he : ((l:ℝ)+3)*A ≤ ε)
    (hh : 0 < h) (hh' : h ≤ 1) (hb : 0 < β) (hv : β ≤ 1) (hl : 2 ≤ l) :
    ∃ u ∈ smallClass l β ε, u.n = n ∧ twoSize u ≤ 3*A*h^((l:ℝ)+β-2) := by
  have hc : Continuous n := by
    simpa only [Pi.add_def,sub_add_cancel] using hf.1.continuous.add (continuous_const (y:=(1:ℝ)))
  obtain ⟨u,rfl⟩ := bundle hc (hf.positive hA hA' hh hh' hb) hs
  refine ⟨u,⟨hs,hf.1.of_le (by exact_mod_cast Nat.le_succ l),fun _ => A,2*A,by positivity,
    ?_,hf.low_order hA hh hh' hb,hf.holder hA hh hb hv⟩,rfl,hf.two_bound hA hh hh' hl⟩
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  linarith

#print axioms bundle
#print axioms scaled.positive
#print axioms scaled.two_bound
#print axioms scaled.medium
end Helmholtz.P1S5Flow
end
