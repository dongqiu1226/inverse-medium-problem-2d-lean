import P1S5GradSegment

/-!
Class C. Lemma 5.9, source/main.tex 3011–3018, 3072–3081.
The segment identity at adjacent intercept orders controls the
uniform spatial Taylor remainder of every angular coefficient.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Flow Helmholtz.P1S5Angular Real Set Metric Filter MeasureTheory
open scoped Topology
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1600000

variable {G : Plane → ℂ} {k l D : ℕ} {κ c h m : ℝ}

theorem component_lipschitz (hg : ConeDecay G c D) (hd : 2*(k+1+l)+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (κ m : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Plane, ‖z‖ ≤ 1 → ∀ y : Plane, ‖y‖ ≤ 1 → ∀ θ,
      ‖datum G κ h m y θ k l - datum G κ h m z θ k l‖ ≤ B * ‖y-z‖ := by
  obtain ⟨B,hB,hb⟩ := raw_upper hg hd hh κ m
  refine ⟨B,hB,?_⟩
  intro z hz y hy θ
  rw [(raw_segment hg hd hh hz hy κ m θ).2]
  exact segment_norm (fun x hx => hb _ (segment_disk hz hy hx) _ _)

theorem raw_sub (a b : GeneratorData) (k l : ℕ) (v : Plane) (t : ℝ) :
    rawGrad a k l v t - rawGrad b k l v t =
      rawGrad (fun i j => a i j - b i j) k l v t := by
  simp only [rawGrad,mul_sub,Finset.sum_sub_distrib]

theorem raw_lipschitz (hg : ConeDecay G c D) (hd : 2*(k+2+l)+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (κ m : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Plane, ‖z‖ ≤ 1 → ∀ y : Plane, ‖y‖ ≤ 1 → ∀ v θ,
      ‖rawGrad (datum G κ h m y θ) k l v θ - rawGrad (datum G κ h m z θ) k l v θ‖ ≤
        B * ‖y-z‖ * ‖v‖ := by
  have he (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (j ≤ l → ∀ z : Plane, ‖z‖ ≤ 1 →
      ∀ y : Plane, ‖y‖ ≤ 1 → ∀ θ,
        ‖datum G κ h m y θ (k+1) j - datum G κ h m z θ (k+1) j‖ ≤ C * ‖y-z‖) := by
    by_cases h : j ≤ l
    · obtain ⟨C,hC,hc⟩ := component_lipschitz hg (k:=k+1) (l:=j) (by omega) hh κ m
      exact ⟨C,hC,fun _ => hc⟩
    exact ⟨0,le_rfl,fun hj => (h hj).elim⟩
  choose C hC hc using he
  refine ⟨∑ i ∈ Finset.range (l+1), (l.choose i:ℝ)*2*C (l-i),?_,?_⟩
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hC _))
  intro z hz y hy v θ
  rw [raw_sub]
  apply (raw_norm _ k l v θ (B:=fun j => C j*‖y-z‖)
    (fun j hj => hc j hj z hz y hy θ)).trans_eq
  simp only [Finset.sum_mul,mul_assoc]

theorem component_taylor (hg : ConeDecay G c D) (hd : 2*(k+2+l)+4 ≤ D)
    (hh : h ∈ Ioc 0 1) (κ m : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Plane, ‖z‖ ≤ 1 → ∀ y : Plane, ‖y‖ ≤ 1 → ∀ θ,
      ‖datum G κ h m y θ k l - datum G κ h m z θ k l -
        rawGrad (datum G κ h m z θ) k l (y-z) θ‖ ≤ B * ‖y-z‖^2 := by
  obtain ⟨B,hB,hb⟩ := raw_lipschitz hg hd hh κ m
  refine ⟨B,hB,?_⟩
  intro z hz y hy θ
  let g := fun u => rawGrad (datum G κ h m u θ) k l (y-z) θ
  have hr := raw_segment hg (k:=k) (l:=l) (by omega) hh hz hy κ m θ
  have he : (∫ x, (g (segmentPt z y x)-g z) ∂segMeasure) =
      datum G κ h m y θ k l - datum G κ h m z θ k l - g z := by
    rw [hr.2,integral_sub hr.1 (integrable_const _),integral_const]
    simp [segMeasure,Measure.real,g]
  rw [← he]
  apply segment_norm
  intro x hx
  have hu : ‖segmentPt z y x-z‖ ≤ ‖y-z‖ := by
    rw [segmentPt,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  exact (hb z hz _ (segment_disk hz hy hx) _ _).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hB)
      (norm_nonneg _)).trans_eq (by ring))

#print axioms component_lipschitz
#print axioms raw_sub
#print axioms raw_lipschitz
#print axioms component_taylor
end Helmholtz.P1S5Cone
end
