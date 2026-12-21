import InxScales

/-!
TeX 2315 and 2481–2482. Explicit target of the Born pairing. The
angle parameter set I is arbitrary, with the same constants and
thresholds for all its points. A vanishing quotient class is converted
back to bounds at every positive real power.
-/
noncomputable section

namespace Helmholtz.Instability.OffAxis

abbrev Values (I : Type*) := ℕ → ℝ → I → ℂ

def Flat {I : Type*} (J : ℕ) (v : Values I) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ N : ℕ, M ≤ N → 1 ≤ N →
    ∀ k : ℝ, Band J N k → ∀ i, ‖v N k i‖ ≤ C * k^(-A)

variable {I : Type*} {J : ℕ} {u v : Values I}

theorem flat_zero (J : ℕ) : Flat J (0 : Values I) := by
  intro _ _
  exact ⟨0,0,le_rfl,by simp⟩

theorem Flat.add (hu : Flat J u) (hv : Flat J v) : Flat J (u+v) := by
  intro A hA
  obtain ⟨C,M,hC,hM⟩ := hu A hA
  obtain ⟨D,L,hD,hL⟩ := hv A hA
  refine ⟨C+D,max M L,add_nonneg hC hD,?_⟩
  intro N hn hN k hk i
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hn
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hM N h₀ hN k hk i) (hL N h₁ hN k hk i))

theorem Flat.const_smul (hu : Flat J u) (a : ℂ) : Flat J (a • u) := by
  intro A hA
  obtain ⟨C,M,hC,hM⟩ := hu A hA
  refine ⟨‖a‖*C,M,by positivity,?_⟩
  intro N hn hN k hk i
  rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM N hn hN k hk i) (norm_nonneg _)

def zeroClass (J : ℕ) (I : Type*) : Submodule ℂ (Values I) where
  carrier := {u | Flat J u}
  add_mem' := fun h k ↦ Flat.add h k
  zero_mem' := flat_zero _
  smul_mem' := fun a _ h ↦ Flat.const_smul h a

abbrev Readout (J : ℕ) (I : Type*) := Values I ⧸ zeroClass J I

def observe (J : ℕ) (I : Type*) : Values I →ₗ[ℂ] Readout J I :=
  (zeroClass J I).mkQ

theorem observed_zero : observe J I u = 0 ↔ Flat J u :=
  Submodule.Quotient.mk_eq_zero _

theorem Flat.loss (hu : Flat J u) {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    (h : ∀ N : ℕ, 1 ≤ N → ∀ k, Band J N k → ∀ i,
      ‖v N k i‖ ≤ b*k^p*‖u N k i‖) : Flat J v := by
  intro A hA
  obtain ⟨C,M,hC,he⟩ := hu (A+p) (by positivity)
  refine ⟨b*C,M,by positivity,?_⟩
  intro N hn hN k hk i
  have hs := (band_data hN hk).2.2
  calc
    _ ≤ _ := h N hN k hk i
    _ ≤ b*k^p*(C*k^(-(A+p))) :=
      mul_le_mul_of_nonneg_left (he N hn hN k hk i) (by positivity)
    _ = b*C*(k^p*k^(-(A+p))) := by ring
    _ = _ := by rw [← Real.rpow_add hs,show p + -(A+p) = -A by ring]

theorem Flat.orderN (hu : Flat J u) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∃ M : ℕ, 0 < C ∧ ∀ N : ℕ, M ≤ N → 1 ≤ N →
      ∀ k : ℝ, Band J N k → ∀ i, ‖u N k i‖ ≤ C * (N:ℝ)^(-A) := by
  obtain ⟨C,M,hC,he⟩ := hu A hA
  refine ⟨C+1,M,by positivity,?_⟩
  intro N hn hN k hk i
  obtain ⟨hu,_,hp⟩ := band_data hN hk
  have hnk : (N:ℝ) ≤ k := (by nlinarith : (N:ℝ) ≤ (N:ℝ)^2).trans hk.1
  exact (he N hn hN k hk i).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_nonpos
      (zero_lt_one.trans_le hu) hnk (by linarith)) (by positivity) (by positivity))

#print axioms flat_zero
#print axioms Flat.add
#print axioms Flat.const_smul
#print axioms observed_zero
#print axioms Flat.loss
#print axioms Flat.orderN

end Helmholtz.Instability.OffAxis
end
