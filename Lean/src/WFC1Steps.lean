import WFC1Adjacent
import WFC1Ordered

/-! Lemma 6.2. The adjacent wave estimates are needed on reachable
profiles only. The diagonal G trace is compared separately. For the
strict transfers x, x i = J y is the extrapolated first jump (including
the reciprocal half-wave factor), not the field on the source patch.
On the unused side of the source one may extend x by exact powers of c. -/
noncomputable section
namespace Helmholtz.Instability.Patch.WFC1
open scoped Classical
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem lift_error {r j : ℕ} (hj : j < 2^r) (L : Y →L[ℂ] X) (hL : ‖L‖ ≤ 1)
    (x y : Y) (α : ℂ) :
    ‖sgn r j • L x - sgn r j • (α • L y)‖ ≤ ‖x - α • y‖ := by
  have he := (L.le_opNorm (x - α • y)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  rw [map_sub,map_smul,one_mul] at he
  rw [← smul_sub]
  rcases sign_unit r j hj with hs|hs <;>
    simpa only [hs,neg_smul,one_smul,norm_neg] using he

theorem carrier_zero (rev : Bool) (c : ℂ) : carrier rev c 0 = 1 := by
  cases rev <;> simp [carrier,turn]

theorem directed_steps {r n : ℕ} {rev : Bool} {ε : ℝ} {c : ℂ}
    {G : X →L[ℂ] X} {P : ℕ → X →L[ℂ] X} {B : X →L[ℂ] ℂ} {u : X}
    {S : ℕ → Y →L[ℂ] X} {D J : Y → Y} {input : ℕ → Y}
    (hc : ‖c‖ = 1) (hε : 0 ≤ ε) (hs : ∀ i < 2^r, ‖S i‖ ≤ 1)
    (hentry : ∀ i < 2^r, P i u = sgn r i • S i (input i))
    (hin : Adjacent (2^r) (carrier rev c) input ε)
    (hout : ∀ y, Orbit (input 0) D J n y →
      Adjacent (2^r) (carrier (!rev) c) (fun j => B (S j y)) ε)
    (hdiag : ∀ m < n, ∀ y, Orbit (input 0) D J m y → ∀ i < 2^r,
      ‖P i (G (S i y)) - sgn r i • S i (D y)‖ ≤ ε)
    (hjump : ∀ m < n, ∀ y, Orbit (input 0) D J m y → ∀ i < 2^r,
      ∃ x : ℕ → Y, x i = J y ∧ Adjacent (2^r) (carrier rev c) x ε ∧
        ∀ j < 2^r, follows rev i j → i ≠ j → P j (G (S i y)) = sgn r j • S j (x j)) :
    Directed r n rev (G.restrictScalars ℝ) (fun i => (P i).restrictScalars ℝ)
      (B.restrictScalars ℝ) u (input 0) (fun i y => carrier rev c i • S i y)
      D J (fun y => B (S 0 y)) (((2^r:ℕ):ℝ)*ε) := by
  have h₀ : 0 < (2:ℕ)^r := pow_pos (by decide) _
  have hle : ε ≤ ((2^r:ℕ):ℝ)*ε :=
    le_mul_of_one_le_left hε (by exact_mod_cast (show (1:ℕ) ≤ 2^r from h₀))
  have hn (i) : carrier rev c i ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [carrier_unit hc]; exact one_ne_zero)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hh := between (carrier_unit hc rev) hε hin h₀ hi
    rw [carrier_zero,div_one] at hh
    change ‖P i u - sgn r i • (carrier rev c i • S i (input 0))‖ ≤ _
    rw [hentry i hi]
    exact (lift_error hi (S i) (hs i hi) (input i) (input 0) (carrier rev c i)).trans hh
  · intro i hi y hy
    have hh := between (carrier_unit hc (!rev)) hε (hout y hy) h₀ hi
    have he : carrier (!rev) c i = (carrier rev c i)⁻¹ := by
      rw [carrier,carrier,show turn (!rev) i = -turn rev i by cases rev <;> simp [turn],zpow_neg]
    rw [carrier_zero,div_one,he] at hh
    change ‖B (carrier rev c i • S i y) - B (S 0 y)‖ ≤ _
    rw [map_smul]
    have ht := norm_smul (carrier rev c i) (B (S i y) - (carrier rev c i)⁻¹ • B (S 0 y))
    rw [smul_sub,smul_inv_smul₀ (hn i),carrier_unit hc,one_mul] at ht
    exact ht.le.trans hh
  · intro m hm y hy i hi j hj hij
    have raw : ‖P j (G (S i y)) - sgn r j • ((carrier rev c j / carrier rev c i) •
        S j (step D J i j y))‖ ≤ ((2^r:ℕ):ℝ)*ε := by
      unfold step
      by_cases he : i = j
      · subst j
        rw [if_pos rfl,div_self (hn i),one_smul]
        exact (hdiag m hm y hy i hi).trans hle
      · obtain ⟨x,hx,hc',hreal⟩ := hjump m hm y hy i hi
        have hh := between (carrier_unit hc rev) hε hc' hi hj
        rw [hx] at hh
        rw [if_neg he,hreal j hj hij he]
        exact (lift_error hj (S j) (hs j hj) (x j) (J y) _).trans hh
    change ‖P j (G (carrier rev c i • S i y)) -
      sgn r j • (carrier rev c j • S j (step D J i j y))‖ ≤ _
    rw [map_smul,map_smul]
    have ht := norm_smul (carrier rev c i) (P j (G (S i y)) - sgn r j •
      ((carrier rev c j / carrier rev c i) • S j (step D J i j y)))
    rw [smul_sub,carrier_unit hc,one_mul] at ht
    have ratio : carrier rev c i * (carrier rev c j / carrier rev c i) = carrier rev c j :=
      mul_div_cancel₀ _ (hn i)
    rcases sign_unit r j hj with hz | hz <;>
      simpa only [hz,neg_smul,one_smul,smul_neg,smul_smul,ratio] using ht.le.trans raw

theorem adjacent_steps {r n : ℕ} {rev : Bool} {ε : ℝ} {c : ℂ}
    {G : X →L[ℂ] X} {P : ℕ → X →L[ℂ] X} {B : X →L[ℂ] ℂ} {u : X}
    {S : ℕ → Y →L[ℂ] X} {D J : Y → Y} {input : ℕ → Y}
    (hc : ‖c‖ = 1) (hε : 0 ≤ ε) (hs : ∀ i < 2^r, ‖S i‖ ≤ 1)
    (hentry : ∀ i < 2^r, P i u = sgn r i • S i (input i))
    (hin : Adjacent (2^r) (carrier rev c) input ε)
    (hout : ∀ y, Orbit (input 0) D J n y →
      Adjacent (2^r) (carrier (!rev) c) (fun j => B (S j y)) ε)
    (hdiag : ∀ m < n, ∀ y, Orbit (input 0) D J m y → ∀ i < 2^r,
      ‖P i (G (S i y)) - sgn r i • S i (D y)‖ ≤ ε)
    (hwrong : ∀ m < n, ∀ y, Orbit (input 0) D J m y → ∀ i < 2^r, ∀ j < 2^r,
      ¬follows rev i j → ‖P j (G (S i y))‖ ≤ ε)
    (hjump : ∀ m < n, ∀ y, Orbit (input 0) D J m y → ∀ i < 2^r,
      ∃ x : ℕ → Y, x i = J y ∧ Adjacent (2^r) (carrier rev c) x ε ∧
        ∀ j < 2^r, follows rev i j → i ≠ j → P j (G (S i y)) = sgn r j • S j (x j)) :
    Steps r n rev (G.restrictScalars ℝ) (fun i => (P i).restrictScalars ℝ)
      (B.restrictScalars ℝ) u (input 0) (fun i y => carrier rev c i • S i y)
      D J (fun y => B (S 0 y)) (((2^r:ℕ):ℝ)*ε) := by
  have hd := directed_steps hc hε hs hentry hin hout hdiag hjump
  refine ⟨hd.incoming,hd.detector,?_⟩
  intro m hm y hy i hi j hj
  by_cases hij : follows rev i j
  · rw [if_pos hij]
    exact hd.transition m hm y hy i hi j hj hij
  · rw [if_neg hij,sub_zero]
    change ‖P j (G (carrier rev c i • S i y))‖ ≤ _
    rw [map_smul,map_smul,norm_smul,carrier_unit hc,one_mul]
    exact (hwrong m hm y hy i hi j hj hij).trans
      (le_mul_of_one_le_left hε (by exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n:=r))))

#print axioms lift_error
#print axioms carrier_zero
#print axioms directed_steps
#print axioms adjacent_steps
end Helmholtz.Instability.Patch.WFC1

