import GeLift

/-!
Appendix B.2, lines 2951–2987. Classification C.
Match the transverse component first. The bilinear eikonal determines
the longitudinal component because its constant term is one. No
Hermitian square or complex implicit function theorem is used.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Vec := Fin 2 → P

def dot (p q : Vec) : P := p 0 * q 0 + p 1 * q 1

def ca (θ : ℝ) := (Real.cos θ : ℂ)
def sa (θ : ℝ) := (Real.sin θ : ℂ)

def forward (θ : ℝ) (p : Vec) : P := C (ca θ) * p 0 + C (sa θ) * p 1
def across (θ : ℝ) (p : Vec) : P := C (ca θ) * p 1 - C (sa θ) * p 0

def Points (θ : ℝ) (p : Vec) : Prop :=
  (p 0).coeff 0 = ca θ ∧ (p 1).coeff 0 = sa θ

theorem unit_cs (θ : ℝ) : ca θ ^ 2 + sa θ ^ 2 = 1 := by
  unfold ca sa
  rw [add_comm]
  exact_mod_cast Real.sin_sq_add_cos_sq θ

theorem unit_poly (θ : ℝ) : (C (ca θ) : P)^2 + C (sa θ)^2 = 1 := by
  rw [← map_pow,← map_pow,← map_add,unit_cs,map_one]

theorem forward_one {θ : ℝ} {p : Vec} (h : Points θ p) :
    (forward θ p).coeff 0 = 1 := by
  rw [forward,coeff_add,coeff_C_mul,coeff_C_mul,h.1,h.2,← pow_two,← pow_two,unit_cs]

theorem across_zero {θ : ℝ} {p : Vec} (h : Points θ p) :
    (across θ p).coeff 0 = 0 := by
  rw [across,coeff_sub,coeff_C_mul,coeff_C_mul,h.1,h.2]
  ring

theorem square_unique {J : ℕ} {p q : P} (h₀ : p.coeff 0 + q.coeff 0 ≠ 0)
    (h : Match J (p^2) (q^2)) : Match J p q := by
  have ht : Vanish (J+1) ((p-q)*(p+q)) := by
    rw [show (p-q)*(p+q) = p^2-q^2 by ring]
    exact vanishes_iff.mp h
  apply vanishes_iff.mpr
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he : Vanish j (p-q) := fun i hi => ih i hi (hi.trans hj)
    have hm := ht j hj
    rw [coeff_mul_first he,coeff_add] at hm
    exact (mul_eq_zero.mp hm).resolve_right h₀

theorem rotated_energy (θ : ℝ) (p : Vec) :
    dot p p = (forward θ p)^2 + (across θ p)^2 := by
  unfold dot forward across
  linear_combination -(p 0 ^ 2 + p 1 ^ 2) * unit_poly θ

theorem recover_first (θ : ℝ) (p : Vec) :
    C (ca θ) * forward θ p - C (sa θ) * across θ p = p 0 := by
  unfold forward across
  linear_combination p 0 * unit_poly θ

theorem recover_second (θ : ℝ) (p : Vec) :
    C (sa θ) * forward θ p + C (ca θ) * across θ p = p 1 := by
  unfold forward across
  linear_combination p 1 * unit_poly θ

theorem match_from_transverse {J : ℕ} {θ : ℝ} {p q : Vec}
    (hp : Points θ p) (hq : Points θ q)
    (hn : Match J (dot p p) (dot q q)) (ha : Match J (across θ p) (across θ q)) :
    ∀ l, Match J (p l) (q l) := by
  have hf : Match J (forward θ p) (forward θ q) := by
    refine square_unique ?_ ?_
    · rw [forward_one hp,forward_one hq]
      norm_num
    · rw [rotated_energy θ p,rotated_energy θ q] at hn
      simpa only [add_sub_cancel_right] using hn.sub (ha.pow 2)
  intro l
  fin_cases l
  · change Match J (p 0) (q 0)
    simpa only [recover_first] using
      ((Match.refl J (C (ca θ))).mul hf).sub ((Match.refl J (C (sa θ))).mul ha)
  · change Match J (p 1) (q 1)
    simpa only [recover_second] using
      ((Match.refl J (C (sa θ))).mul hf).add ((Match.refl J (C (ca θ))).mul ha)

theorem mixed_scale (J : ℕ) (p : P) (z : ℂ) (a : Table) :
    mixed J p (fun i n => z * a i n) = C z * mixed J p a := by
  unfold mixed scalar tower
  simp only [Finset.mul_sum,map_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro n _
  ring

abbrev VectorTable := Fin 2 → Table

def gradJet (J : ℕ) (p : P) (g : VectorTable) : Vec := fun l => mixed J p (g l)

def angleTable (θ : ℝ) (g : VectorTable) : Table :=
  fun i n => ca θ * g 1 i n - sa θ * g 0 i n

def PlaneWave (θ : ℝ) (g : VectorTable) : Prop :=
  g 0 0 0 = ca θ ∧ g 1 0 0 = sa θ ∧ g 0 0 1 = -sa θ ∧ g 1 0 1 = ca θ

theorem PlaneWave.points {θ : ℝ} {g : VectorTable} (h : PlaneWave θ g)
    (J : ℕ) {p : P} (hp : Vanish 1 p) :
    Points θ (gradJet J p g) :=
  ⟨(mixed_base J hp (g 0)).trans h.1,(mixed_base J hp (g 1)).trans h.2.1⟩

theorem angle_table_eq (J : ℕ) (p : P) (g : VectorTable) (θ : ℝ) :
    mixed J p (angleTable θ g) = across θ (gradJet J p g) := by
  unfold angleTable across gradJet
  rw [mixed_sub J p (fun i n => ca θ * g 1 i n) (fun i n => sa θ * g 0 i n),
    mixed_scale,mixed_scale]

theorem align_initial (J : ℕ) {θ : ℝ} {g : VectorTable} {v : Vec}
    (hw : PlaneWave θ g) (hv : Points θ v)
    (hn : ∀ a : ℕ → ℂ, Match J
      (dot (gradJet J (correction J a) g) (gradJet J (correction J a) g)) (dot v v)) :
    ∃ a : ℕ → ℂ, ∀ l, Match J (gradJet J (correction J a) g l) (v l) := by
  have h₀ : angleTable θ g 0 0 = (across θ v).coeff 0 := by
    rw [across_zero hv,angleTable,hw.1,hw.2.1]
    ring
  have h₁ : angleTable θ g 0 1 ≠ 0 := by
    rw [angleTable,hw.2.2.1,hw.2.2.2]
    have he : ca θ * ca θ - sa θ * -sa θ = 1 := by
      linear_combination unit_cs θ
    rw [he]
    exact one_ne_zero
  obtain ⟨a,ha⟩ := choose_correction J (angleTable θ g) (across θ v) h₀ h₁
  rw [angle_table_eq] at ha
  exact ⟨a,match_from_transverse (hw.points J (correction_zero J a)) hv (hn a) ha⟩

#print axioms unit_cs
#print axioms unit_poly
#print axioms forward_one
#print axioms across_zero
#print axioms square_unique
#print axioms rotated_energy
#print axioms recover_first
#print axioms recover_second
#print axioms match_from_transverse
#print axioms mixed_scale
#print axioms PlaneWave.points
#print axioms angle_table_eq
#print axioms align_initial
end Helmholtz.Concentration.BTwo.Ge
end
