import ChartModel21
import WFC1FinishPhysical

/-! Reduction of the two output properties to estimates on ordinary
disk Weyl operators. There is no sphere, chart inverse, or physical
scattering profile in the flat-space input. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp}
set_option maxHeartbeats 2400000

def disk (A : Op ℂ LocalOp) (t : ℕ → ℝ) (φ : C(ℂ,ℝ)) (s : Sym) : Family (Waves area) :=
  fun n => (spatial φ).comp ((realOp A (t n) (s n).1 +
    Complex.I • realOp A (t n) (s n).2).comp (spatial φ))

def DiskWavefront (A : Op ℂ LocalOp) :=
  ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → StrictAnti t → Tendsto t atTop (𝓝 0) →
  ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball (0:ℂ) 4 →
  ∀ s : Sym, SymbolSequence (fun _ => 1) (fun n => (s n).1) →
    SymbolSequence (fun _ => 1) (fun n => (s n).2) →
    (∃ K : Set PhasePt, IsCompact K ∧ ∀ n x, x ∉ K → valueAt s n x = 0) →
  ∀ u : ℕ → Waves area, Moderate t u →
    let v := fun n => disk A t φ s n (u n)
    (∀ z : ℂ, ‖z‖ < 4 → TightAt t v z) ∧
    (∀ x : PhasePt, ‖x.1‖ < 4 → silent t u x → silent t v x) ∧
    ∀ x : PhasePt, ‖x.1‖ < 4 → (∀ᶠ z in 𝓝 x.1, φ z = 1) →
      (∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ V, valueAt s n y = 1) →
        silent t (fun n => u n - v n) x

variable (p : Transfer ν M a D f) (S : SphereChart (Waves ν))

theorem read_packed {φ : C(ℂ,ℝ)} (h : tsupport φ ⊆ D)
    (s : Sym) (n : ℕ) (u : Waves ν) :
    p.read (packed A p k φ s n u) = disk A (scale k) φ s n (p.read u) := by
  let v := (realOp A (scale k n) (s n).1 + Complex.I • realOp A (scale k n) (s n).2)
    (spatial φ (p.read u))
  change p.read (p.lift (spatial φ v)) = spatial φ v
  apply Lp.ext
  filter_upwards [p.recovery (spatial φ v),p.read_ae (p.lift (spatial φ v)),
    pointwise_ae area (value φ) v] with x hx hy hz
  by_cases hm : coordinates x ∈ D
  · exact hx hm
  have hφ : φ (coordinates x) = 0 := image_eq_zero_of_notMem_tsupport (fun he => hm (h he))
  rw [hy,indicator_of_notMem (show x ∉ patch D from hm)]
  change 0 = pointwise area (value φ) v x
  rw [hz]
  change 0 = (φ (coordinates x):ℂ) * v x
  simp [hφ]

theorem output_cut (ht : ∀ n, 0 < scale k n) (ha : StrictAnti (scale k))
    (hz : Tendsto (scale k) atTop (𝓝 0)) (hw : DiskWavefront A) :
    OutputCut p k (calculus A p S k) := by
  have hd (z : ℂ) (h : z ∈ D) : ‖z‖ < 4 := by
    have h₂ : ‖z‖ ≤ 2 := by simpa using p.small h
    linarith
  have act (Q : Family (Waves ν)) (w : ℕ → Waves ν) (hm : Moderate (scale k) w)
      (s : Sym) (φ : C(ℂ,ℝ)) (K : Set PhasePt) (h : Supported M D φ s K)
      (hr : SmoothingError S k (Q - packed A p k φ s)) :
      let u := fun n => p.read (w n)
      let v := fun n => disk A (scale k) φ s n (u n)
      (∀ z ∈ D, TightAt (scale k) (fun n => p.read (Q n (w n))) z) ∧
      (∀ x : PhasePt, x.1 ∈ D → silent (scale k) u x →
        silent (scale k) (fun n => p.read (w n) - p.read (Q n (w n))) x) ∧
      ∀ x ∈ K, (∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ V, valueAt s n y = 1) →
        silent (scale k) (fun n => p.read (w n) - p.read (Q n (w n))) x := by
    intro u v
    obtain ⟨hf,hc,hs,hK,hsub,hone,h₁,h₂,h₃⟩ := h
    have hu : Moderate (scale k) u :=
      mod_product ht (mod_const _ p.read) hm (fun _ => p.read.le_opNorm _)
    have hball : tsupport φ ⊆ Metric.ball (0:ℂ) 4 := by
      intro z h
      simpa using hd z (hs h)
    obtain ⟨tight,ps,id⟩ := hw _ ht ha hz φ hf hc hball s h₁ h₂ ⟨K,hK,h₃⟩ u hu
    let r := fun n => p.read (Q n (w n)) - v n
    have rapid : Negligible (scale k) r := by
      have e : r = fun n => p.read ((Q - packed A p k φ s) n (w n)) := by
        funext n
        simp only [r,v,u,Pi.sub_apply,ContinuousLinearMap.sub_apply,map_sub,read_packed p hs]
      rw [e]
      exact rapid_product ht (mod_const _ p.read) (negligible_apply ht hr.1 hm)
        (fun _ => p.read.le_opNorm _)
    have off : Negligible (scale k) (fun n => -r n) := rapid_dom rapid (fun n => (norm_neg _).le)
    refine ⟨?_,?_,?_⟩
    · intro z h
      have rt : TightAt (scale k) (fun n => -r n) z := by
        apply tight_quiet ht hz
        exact ⟨1,one_pos,fun φ _ _ _ => rapid_product ht (mod_const _ (spatial φ)) off
          (fun n => (spatial φ).le_opNorm _)⟩
      have t' := (tight z (hd _ h)).sub ht rt
      have eq : (fun n => v n - -r n) = fun n => p.read (Q n (w n)) := by
        funext n
        unfold r
        abel
      exact eq ▸ (show TightAt (scale k) (fun n => v n - -r n) z from t')
    · intro x h hx
      have h' := silent_sub (silent_sub hx (ps x (hd _ h) hx)) (silent_rapid rapid x)
      simpa only [r,v,u,sub_sub_sub_cancel_right] using h'
    intro x hx he
    have h' := silent_sub (id x (hd _ (hsub hx).1) (hone x hx) he) (silent_rapid rapid x)
    simpa only [r,v,u,sub_sub_sub_cancel_right] using h'
  constructor
  · rintro Q ⟨_,s,φ,K,h,hr⟩ w hm
    exact (act Q w hm s φ K h hr).1
  intro Q hQ w hm x hx he
  rcases he with silent|core
  · obtain ⟨_,s,φ,K,h,hr⟩ := hQ
    exact (act Q w hm s φ K h hr).2.1 x hx silent
  obtain ⟨s,⟨φ,K,h,hr⟩,V,ho,hx',hv⟩ := core
  have hK : x ∈ K := by
    by_contra hn
    obtain ⟨n,hh⟩ := hv.exists
    exact one_ne_zero ((hh x hx').symm.trans (h.2.2.2.2.2.2.2.2 n x hn))
  exact (act Q w hm s φ K h hr).2.2 x hK ⟨V,ho.mem_nhds hx',hv⟩

#print axioms output_cut
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
