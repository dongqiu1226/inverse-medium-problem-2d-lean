import JetCompactness
import RobustEscape
import LargerRadius

/- The assumption on the closure is displayed separately. Pointwise
nontrapping of members of an arbitrary nonclosed class is not used as
a substitute for nontrapping of its limits. The compactness premise of
robust_escape is now proved from uniform bounds and fixed support. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {S : Set (Plane → ℝ)} {m n : Plane → ℝ} {C R : ℝ}

def boundedClosure (S : Set (Plane → ℝ)) (C R : ℝ) : Set (Plane → ℝ) :=
  {m | Coefficient m C ∧ flatOutside m R ∧
    ∀ δ : ℝ, 0 < δ → ∃ n ∈ S, ∀ z, |m z-n z| ≤ δ}

theorem in_boundedClosure (hm : Coefficient m C) (hf : flatOutside m R)
    (h : m ∈ S) : m ∈ boundedClosure S C R := by
  refine ⟨hm,hf,fun δ hδ => ⟨m,h,?_⟩⟩
  intro z
  simpa using hδ.le

theorem compact_boundedClosure (S : Set (Plane → ℝ)) (C R : ℝ) :
    compactC1 (boundedClosure S C R) := by
  intro f hf
  obtain ⟨m,hc,hR,σ,hσ,ha⟩ := extract_medium
    (fun i => (hf i).1) (fun i => (hf i).2.1)
  refine ⟨m,⟨hc,hR,?_⟩,σ,hσ,ha⟩
  intro δ hp
  obtain ⟨i,hi⟩ := (ha (δ/2) (by positivity)).exists
  obtain ⟨n,hn,hh⟩ := (hf (σ i)).2.2 (δ/2) (by positivity)
  refine ⟨n,hn,fun z => ?_⟩
  have hb := (hi z).1
  rw [abs_sub_comm] at hb
  have ha' := abs_add_le (m z - f (σ i) z) (f (σ i) z - n z)
  rw [sub_add_sub_cancel] at ha'
  linarith [hh z]

theorem to_larger_disk (hm : m ∈ boundedClosure S C R)
    {ρ : ℝ} (hρ : R ≤ ρ) : flatOutside m ρ := by
  intro z hz
  exact hm.2.1 z (lt_of_le_of_lt hρ hz)

theorem closure_escape (hS : S.Nonempty)
    (hc : ∀ m ∈ S, Coefficient m C) (hf : ∀ m ∈ S, flatOutside m R)
    (hl : ∀ m ∈ boundedClosure S C R, leaves m R) {ρ : ℝ} (hρ : R ≤ ρ) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧
      ∀ m ∈ boundedClosure S C R, ∀ n : Plane → ℝ, ∀ D : ℝ, Coefficient n D →
      flatOutside n ρ → C1Close m n η →
      ∀ Y Q : ℝ → Plane, solves n Y Q → ∀ a b : ℝ, energy n Y Q a = 1 →
        ‖Y a‖ ≤ ρ → T ≤ |b-a| → ρ < ‖Y b‖ := by
  obtain ⟨m,hm⟩ := hS
  have hR : R ≤ ρ+1 := by linarith
  apply robust_escape (compact_boundedClosure S C R) (C := C)
  · exact fun _ hn => hn.1
  · exact fun _ hn => to_larger_disk hn hR
  · exact fun n hn => (hl n hn).enlarge hn.1 hn.2.1 hR
  exact ⟨m,in_boundedClosure (hc _ hm) (hf _ hm) hm⟩

theorem closed_class_escape (hS : S.Nonempty)
    (hc : ∀ m ∈ S, Coefficient m C) (hf : ∀ m ∈ S, flatOutside m R)
    (hcl : ∀ m ∈ boundedClosure S C R, m ∈ S)
    (hl : ∀ m ∈ S, leaves m R) {ρ : ℝ} (hρ : R ≤ ρ) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧
      ∀ m ∈ S, ∀ n : Plane → ℝ, ∀ D : ℝ, Coefficient n D → flatOutside n ρ →
      C1Close m n η → ∀ Y Q : ℝ → Plane, solves n Y Q → ∀ a b : ℝ,
        energy n Y Q a = 1 → ‖Y a‖ ≤ ρ → T ≤ |b-a| → ρ < ‖Y b‖ := by
  obtain ⟨T,η,ht,he,h⟩ := closure_escape hS hc hf (fun m hm => hl m (hcl m hm)) hρ
  exact ⟨T,η,ht,he,fun m hm => h m (in_boundedClosure (hc _ hm) (hf _ hm) hm)⟩

#print axioms in_boundedClosure
#print axioms compact_boundedClosure
#print axioms to_larger_disk
#print axioms closure_escape
#print axioms closed_class_escape
end Helmholtz.Concentration.Virial
end
