import ChartOutput21

/-! From scalar semiclassical estimates on arbitrary test vectors to
the disk wavefront rules. The constants in the estimates are chosen
before the vector. The interior test and the frequency tail use the
same two-sided spatial mask. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {A : Op ℂ LocalOp} {t : ℕ → ℝ} {u : ℕ → Waves area}
set_option maxHeartbeats 2400000

def SmoothDisk (φ : C(ℂ,ℝ)) (s : Sym) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Metric.ball (0:ℂ) 4 ∧
  SymbolSequence (fun _ => 1) (fun n => (s n).1) ∧
  SymbolSequence (fun _ => 1) (fun n => (s n).2) ∧
  ∃ K : Set PhasePt, IsCompact K ∧ ∀ n x, x ∉ K → valueAt s n x = 0

/-- The local elliptic estimate for Fourier samples and the
constant-symbol case of the local composition formula. -/
def SampleEstimate (A : Op ℂ LocalOp) :=
  ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
  ∀ φ s, SmoothDisk φ s → ∀ x : PhasePt, ‖x.1‖ < 4 →
  ∀ b : Slice ℂ, ContDiff ℝ ∞ b → HasCompactSupport b → ∀ c : ℂ,
    (b x ≠ 0 ∨ ((∀ᶠ z in 𝓝 x.1, φ z = 1) ∧
      ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ V, valueAt s n y = c)) →
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ ψ : C(ℂ,ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    Function.support ψ ⊆ Metric.ball x.1 ρ →
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ ξ ∈ Metric.ball x.2 ρ, ∀ v : Waves area,
    ‖sample ψ (t n) ξ (c • v - disk A t φ s n v)‖ ≤
      C * (‖realOp A (t n) b v‖ + t n ^ N * ‖v‖)

/-- Nonstationary phase beyond a fixed compact momentum set. -/
def ExteriorEstimate (A : Op ℂ LocalOp) :=
  ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
  ∀ φ s, SmoothDisk φ s → ∃ R : ℝ, ∀ T ≥ R,
    ∀ ψ : C(ℂ,ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ v : Waves area,
      ‖outside ψ T (t n) (disk A t φ s n v)‖ ≤ C * t n ^ N * ‖v‖ ^ 2

theorem sample_silent (localEst : SampleEstimate A) (ht : ∀ n, 0 < t n)
    (hz : Tendsto t atTop (𝓝 0)) {φ s} (hs : SmoothDisk φ s)
    {x : PhasePt} (hx : ‖x.1‖ < 4) {b : Slice ℂ} (hb : ContDiff ℝ ∞ b)
    (hk : HasCompactSupport b) (c : ℂ)
    (hg : b x ≠ 0 ∨ ((∀ᶠ z in 𝓝 x.1, φ z = 1) ∧
      ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ V, valueAt s n y = c))
    (hm : Moderate t u) (hr : Negligible t (fun n => realOp A (t n) b (u n))) :
    silent t (fun n => c • u n - disk A t φ s n (u n)) x := by
  obtain ⟨ρ,hρ,test⟩ := localEst t ht hz φ s hs x hx b hb hk c hg
  obtain ⟨j,B,hB,modu⟩ := hm
  refine ⟨ρ,hρ,?_⟩
  intro ψ hc hu hp d
  obtain ⟨C,hC,h⟩ := test ψ hc hu hp (d+j)
  obtain ⟨L,hL⟩ := hr d
  refine ⟨C*(L+B),?_⟩
  filter_upwards [h,modu,hL] with n hn hn' hn'' ξ hξ
  have pos := ht n
  refine (hn ξ hξ (u n)).trans ?_
  calc
    _ ≤ C * (L * t n ^ d + t n ^ (d+j) * (B*(t n ^ j)⁻¹)) :=
      mul_le_mul_of_nonneg_left (add_le_add hn'' (mul_le_mul_of_nonneg_left hn' (by positivity))) hC
    _ = _ := by rw [pow_add]; field_simp

theorem exterior_tight (ext : ExteriorEstimate A) (ht : ∀ n, 0 < t n)
    (hz : Tendsto t atTop (𝓝 0)) {φ s} (hs : SmoothDisk φ s)
    (hm : Moderate t u) (z : ℂ) : TightAt t (fun n => disk A t φ s n (u n)) z := by
  obtain ⟨R,h⟩ := ext t ht hz φ s hs
  obtain ⟨j,B,hB,modu⟩ := hm
  refine ⟨1,one_pos,R,?_⟩
  intro T hT ψ hc hk _ d
  obtain ⟨C,hC,test⟩ := h T hT ψ hc hk (d+j*2)
  refine ⟨C*B^2,?_⟩
  filter_upwards [test,modu] with n hn hn'
  have pos := ht n
  refine (hn (u n)).trans ?_
  calc
    _ ≤ C * t n ^ (d+j*2) * (B*(t n ^ j)⁻¹)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn' _) (by positivity)
    _ = _ := by rw [pow_add,pow_mul]; field_simp

theorem disk_front (loc : Localization A) (localEst : SampleEstimate A)
    (ext : ExteriorEstimate A) : DiskWavefront A := by
  intro t ht ha hz φ hc hk hd s hr hi hK u hm v
  have hs : SmoothDisk φ s := ⟨hc,hk,hd,hr,hi,hK⟩
  refine ⟨fun z _ => exterior_tight ext ht hz hs hm z,?_,?_⟩
  · intro x hx silentU
    have h := (loc t ht ha hz u hm x hx).mpr silentU
    obtain ⟨b,hb,hk,hx',hne⟩ := not_not.mp h
    have hneg := sample_silent localEst ht hz hs hx hb hk 0 (Or.inl hx') hm hne
    have zero : Negligible t (fun _ => (0 : Waves area)) :=
      fun d => ⟨0,Eventually.of_forall fun n => by simp⟩
    have r := silent_sub (silent_rapid zero x) hneg
    simpa only [zero_smul,zero_sub,neg_neg] using r
  intro x hx hφ he
  have hzero : HasCompactSupport (0 : Slice ℂ) :=
    HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)
  have r := sample_silent (b := (0 : Slice ℂ)) localEst ht hz hs hx contDiff_const hzero 1 (Or.inr ⟨hφ,he⟩) hm
    (fun d => ⟨0,Eventually.of_forall fun n => by
      change ‖realOp A (t n) (0 : Slice ℂ) (u n)‖ ≤ _
      rw [map_zero,zero_apply,norm_zero,zero_mul]⟩)
  simpa only [one_smul] using r

#print axioms disk_front
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
