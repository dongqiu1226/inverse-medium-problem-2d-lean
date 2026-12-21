import RealLocal

/- A sequential semiclassical estimate has sequence-dependent constants.
   This extracts ONE threshold for the full real-frequency window and
   all admissible traces, without assuming continuity of the selection. -/
noncomputable section
open Filter Set Topology
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip

theorem uniform_of_sequences {X : Type} [NormedAddCommGroup X]
    (A : ℝ → ℝ → X → Prop) (J : ℕ)
    (hs : ∀ (N k : ℕ → ℝ) (u : ℕ → X),
      (∀ i, 1 ≤ N i ∧ k i ∈ Icc ((N i)^2) ((N i)^J) ∧ A (N i) (k i) (u i)) →
      Tendsto N atTop atTop → StrictAnti (fun i => (k i)⁻¹) →
      Tendsto (fun i => (k i)⁻¹) atTop (𝓝 0) →
      Negligible (fun i => (k i)⁻¹) u) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ u, A N k u → ‖u‖ ≤ N^(-a) := by
  classical
  by_contra bad
  rw [eventually_atTop] at bad
  push_neg at bad
  choose n hn k hk u hu hbad using bad
  let b : ℕ → ℝ := Nat.rec 1 (fun _ x => k x + 1)
  have lower (x : ℝ) (hx : 1 ≤ x) : x ≤ k x := by
    have h := hn x
    exact le_trans (show x ≤ (n x)^2 by nlinarith) (hk x).1
  have step (i : ℕ) : b (i+1) = k (b i) + 1 := rfl
  have growth (i : ℕ) : (i:ℝ)+1 ≤ b i := by
    induction i with
    | zero => simp [b]
    | succ i ih =>
      rw [step,Nat.cast_succ]
      linarith [lower (b i) (by linarith [Nat.cast_nonneg (α:=ℝ) i])]
  have hb (i : ℕ) : 1 ≤ b i := by linarith [growth i,Nat.cast_nonneg (α:=ℝ) i]
  have hn' (i : ℕ) := (hb i).trans (hn (b i))
  have hk' (i : ℕ) := (hn' i).trans
    ((show n (b i) ≤ n (b i)^2 by nlinarith [hn' i]).trans (hk (b i)).1)
  have hN : Tendsto (fun i => n (b i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (show (i:ℝ) ≤ n (b i) by
      linarith [growth i,hn (b i)])) tendsto_natCast_atTop_atTop
  have hK : Tendsto (fun i => k (b i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (show n (b i) ≤ k (b i) from
      (show n (b i) ≤ n (b i)^2 by nlinarith [hn' i]).trans (hk (b i)).1)) hN
  have hmono : StrictMono (fun i => k (b i)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (show k (b i) < b (i+1) by rw [step]; linarith).trans_le (lower (b (i+1)) (hb (i+1)))
  have hanti : StrictAnti (fun i => (k (b i))⁻¹) := by
    intro i j hij
    simpa only [one_div] using (one_div_lt_one_div_of_lt (zero_lt_one.trans_le (hk' i)) (hmono hij))
  obtain ⟨r,hr⟩ := exists_nat_gt (a+1)
  obtain ⟨C,hC⟩ := hs (fun i => n (b i)) (fun i => k (b i)) (fun i => u (b i))
    (fun i => ⟨hn' i,hk (b i),hu (b i)⟩) hN hanti (tendsto_inv_atTop_zero.comp hK) r
  obtain ⟨i,hi,hlarge⟩ := (hC.and (hN.eventually (eventually_ge_atTop C))).exists
  apply (hbad (b i)).not_ge
  have hp := zero_lt_one.trans_le (hn' i)
  have hnk : n (b i) ≤ k (b i) :=
    (show n (b i) ≤ n (b i)^2 by nlinarith [hn' i]).trans (hk (b i)).1
  refine hi.trans ?_
  calc
    _ ≤ n (b i) * (n (b i))⁻¹ ^ r := by
      apply mul_le_mul hlarge _ (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hk' i))) _) hp.le
      exact pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans (hk' i)))
        (by simpa only [one_div] using one_div_le_one_div_of_le hp hnk) _
    _ = n (b i) ^ (1-(r:ℝ)) := by
      rw [Real.rpow_sub hp,Real.rpow_one,Real.rpow_natCast,inv_pow,div_eq_mul_inv]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (hn' i) (by linarith)

/-- From the comparison along individual sequences to a common
threshold over every allowed pair of neighbouring visits. -/
theorem uniform_near {r p : ℕ} (h : LensData r p) (J : ℕ)
    (G : ℝ → LocalOp) (rev : Bool) (W : ℝ → ℝ → GlobalWave → Prop)
    (hs : ∀ i < 2^r, ∀ j < 2^r, follows rev i j → i ≤ j+1 → j ≤ i+1 →
      ∀ a < 2^r, ∀ b < 2^r, i+b = a+j →
      ∀ (N k : ℕ → ℝ) (y : ℕ → GlobalWave),
      (∀ l, 1 ≤ N l ∧ k l ∈ Icc ((N l)^2) ((N l)^J) ∧ W (N l) (k l) (y l)) →
      Tendsto N atTop atTop → StrictAnti (fun l => (k l)⁻¹) →
      Tendsto (fun l => (k l)⁻¹) atTop (𝓝 0) →
      Negligible (fun l => (k l)⁻¹) (fun l =>
        traceAt r (panels h (N l)) (G (k l)) i (y l) j -
        traceAt r (panels h (N l)) (G (k l)) a (y l) b)) (d : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ y, W N k y →
      NearSource r (panels h N) (G k) rev y (N^(-d)) := by
  classical
  let ok := fun i j a b : ℕ => follows rev i j ∧ i ≤ j+1 ∧ j ≤ i+1 ∧ i+b = a+j
  let delta := fun (i j a b : ℕ) (N k : ℝ) (y : GlobalWave) =>
    traceAt r (panels h N) (G k) i y j - traceAt r (panels h N) (G k) a y b
  have all : ∀ᶠ N : ℝ in atTop, ∀ i j a b : Fin (2^r), ok i j a b →
      ∀ k ∈ Icc (N^2) (N^J), ∀ y, W N k y → ‖delta i j a b N k y‖ ≤ N^(-d) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases ho : ok i j a b
    · let A := fun (N k : ℝ) (z : GlobalWave) =>
        ∃ y, W N k y ∧ z = delta i j a b N k y
      have ht : ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ z, A N k z → ‖z‖ ≤ N^(-d) := by
        refine uniform_of_sequences A J ?_ d
        intro N k z hz hN hanti hzero
        choose y hy he using (show ∀ l, ∃ y, W (N l) (k l) y ∧
          z l = delta i j a b (N l) (k l) y from fun l => (hz l).2.2)
        rw [funext he]
        exact hs i i.isLt j j.isLt ho.1 ho.2.1 ho.2.2.1 a a.isLt b b.isLt ho.2.2.2
          N k y (fun l => ⟨(hz l).1,(hz l).2.1,hy l⟩) hN hanti hzero
      exact ht.mono fun _ H _ k hk y hy => H k hk _ ⟨y,hy,rfl⟩
    · exact Eventually.of_forall fun _ hf => (ho hf).elim
  filter_upwards [all] with N H
  intro k hk y hy i hi j hj hf h₁ h₂ a ha b hb he
  exact H ⟨i,hi⟩ ⟨j,hj⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨hf,h₁,h₂,he⟩ k hk y hy
end Helmholtz.Instability.P1HS.Cone.WFC1
end
