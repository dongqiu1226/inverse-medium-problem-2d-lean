import FinishB3Times

/-! Joint choice of the Hölder seminorm required by the observation
and the Lipschitz seminorm required by the phase estimate. The fields
depending on the parametrix are set by MeasuredAtlas.observation and
the physical Green kernel is fixed by the later chosenGreenE step. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Incoming Incoming.Boundary
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey} {R A ε γ : ℝ}
  {β : ℝ} {l : ℕ}

theorem clock_regular (h : Jets 5 0 univ
    (fun i : S => Function.uncurry (regularTime s i.val))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n ∈ S, PhaseLift.Regular (regularTime s n) M := by
  have h₁ := h.derivative
  have h₂ := h₁.derivative
  have h₃ := h₂.derivative
  have h₄ := h₃.derivative
  obtain ⟨M,hM,w⟩ := h₄.lip convex_univ
  refine ⟨M,hM,?_⟩
  intro n hn
  let i : S := ⟨n,hn⟩
  refine ⟨fun x => h.diff i (mem_univ x),fun x => h₁.diff i (mem_univ x),
    fun x => h₂.diff i (mem_univ x),fun x => h₃.diff i (mem_univ x),?_⟩
  intro x y
  have ht := w i x (mem_univ _) y (mem_univ _)
  rw [Real.rpow_one] at ht
  exact ht

theorem clock_holder (h : Jets l β univ
    (fun i : S => Function.uncurry (regularTime s i.val))) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ n ∈ S, HolderTop (regularTime s n) l β H := by
  obtain ⟨H,hH,w⟩ := (h.bound l le_rfl).2
  exact ⟨H,hH,fun n hn =>
    ⟨contDiff_iff_contDiffAt.mpr (fun x => h.regular ⟨n,hn⟩ x (mem_univ _)),
      fun x y => w ⟨n,hn⟩ _ (mem_univ x) _ (mem_univ y)⟩⟩

theorem Geometry.observation (h : Geometry hs R) (hR : s.b < R)
    (hf : SmoothBound S A) (hS : S ⊆ Diff.regular l β ε)
    (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ o : Observation, (l:ℝ)+β = order o.degree o.β ∧
      (∀ n ∈ S, PhaseLift.Regular (regularTime s n) o.M) ∧
      ∀ n ∈ S, HolderTop (regularTime s n) (o.degree+1) o.β o.H := by
  have hl : 4 ≤ l := by exact_mod_cast (by linarith : (4:ℝ) ≤ l)
  obtain ⟨M,hM,hr⟩ := clock_regular
    (h.clock (n:=3) hR (fifth hf) le_rfl zero_le_one)
  have hh : Jets l β univ (fun i : S => Function.uncurry (regularTime s i.val)) := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, l = k+2 := ⟨l-2,by omega⟩
    subst l
    exact h.clock hR (prior hS hb.le hu) hb.le hu
  obtain ⟨H,hH,ht⟩ := clock_holder hh
  let o : Observation :=
    { degree := l-1, β := β, H := H, M := M, W := 1, c := 1, B := 1, C := 1,
      U := 1, V := 1, P := 1, ρ := 1, hβ := hb, hH := hH, hM := hM,
      hW := zero_le_one, hc := one_pos, hU := zero_le_one, hV := zero_le_one,
      hρ := one_pos, green := 0 }
  have hd : o.degree+1 = l := by change l-1+1 = l; omega
  refine ⟨o,?_,hr,?_⟩
  · rw [order,hd] <;> rfl
  rw [hd]
  exact ht

theorem reference_times (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (hS : S ⊆ Diff.regular l β ε)
    (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ o : Observation, (l:ℝ)+β = order o.degree o.β ∧
      (∀ n ∈ S, PhaseLift.Regular (regularTime (reference d) n) o.M) ∧
      ∀ n ∈ S, HolderTop (regularTime (reference d) n) (o.degree+1) o.β o.H :=
  Geometry.observation (hs:=hs) ⟨hne,d.simple⟩
    (by change 1+γ < 1+4*γ; linarith [d.pos]) hf hS hb hu hm

#print axioms reference_times
end Helmholtz.Simple.Upper.Uniform
end
