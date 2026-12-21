import WFB3SharpAssembly

/- Lemma 5.8, main.tex 2054–2060. The hypotheses below are deliberately
   single-medium statements, before any angular separation parameter N
   is chosen. In particular the forward representation and cut-off
   bound still have to be instantiated on the same physical class. -/
noncomputable section
namespace Helmholtz.Simple.ModeEstimate
open Helmholtz.Data Helmholtz.P1S5Flow Filter Set MeasureTheory
open Helmholtz.Concentration.Angular (mode rotate_pure rot signedPolar mode_zero)
open scoped Topology Real
set_option maxHeartbeats 1600000

def phase (θ : ℝ) (i j : ℕ) (s t : Bool) :=
  Complex.exp (((((signedIndex i s + signedIndex j t : ℤ) : ℝ) * θ) : ℝ) * Complex.I)

def unitRot (θ : ℝ) := Complex.exp ((θ:ℂ) * Complex.I)

def localized (u : Medium) : Prop := ∀ z, 1/4 ≤ ‖z‖ → u.n z = 1

theorem supported {u : Medium} {N : ℕ} {a m : ℝ} (hu : u.n = signedPolar N a m) :
    localized u := by
  intro z hz
  simp [hu,signedPolar,mode_zero N (Or.inr hz)]

theorem exchange {N : ℕ} (hN : 0 < N) {a m : ℝ} {u v : Medium}
    (hu : u.n = signedPolar N a m) (hv : v.n = signedPolar N (-a) m) :
    (∀ z, u.n (rot (unitRot (π / N)) z) = v.n z) ∧
    (∀ z, v.n (rot (unitRot (π / N)) z) = u.n z) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hu' : ‖unitRot (π/N)‖ = 1 := by simp [unitRot,Complex.norm_exp]
  have hpow : unitRot (π/N)^N = -1 := by
    unfold unitRot
    rw [← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  have hm (z : Plane) : mode N (rot (unitRot (π/N)) z) = -mode N z := by
    simp [mode,rotate_pure N hu',hpow]
  constructor <;> intro z <;> simp only [hu,hv,signedPolar,hm] <;> ring

abbrev Projection := ℕ → ℕ → Bool → Bool → Pattern →L[ℂ] Pattern

def project (P : Projection) (f : Pattern) : Modes := fun i j s t => P i j s t f

def Reconstruction (P : Projection) : Prop :=
  ∀ f : Pattern, Tendsto (fun L : ℕ => ∑ p ∈ Finset.range L, shell (project P f) p)
    atTop (𝓝 f)

def RotationLaw (S : Set Medium) (F : Forward) (P : Projection) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ θ : ℝ, (∀ z, u.n (rot (unitRot θ) z) = v.n z) →
    ∀ k : ℝ, 1 ≤ k → ∀ i j s t, phase θ i j s t • P i j s t (F u k) = P i j s t (F v k)

theorem difference_covariant {S : Set Medium} {F : Forward} {P : Projection}
    (hr : RotationLaw S F P) {u v : Medium} (hu : u ∈ S) (hv : v ∈ S)
    {N : ℕ} (hN : 0 < N) {a m k : ℝ} (hk : 1 ≤ k)
    (hp : u.n = signedPolar N a m) (hm : v.n = signedPolar N (-a) m) :
    covariance N (project P (F u k - F v k)) := by
  obtain ⟨h₁,h₂⟩ := exchange hN hp hm
  intro i j s t
  have he : phase (π/N) i j s t • P i j s t (F u k - F v k) =
      -P i j s t (F u k - F v k) := by
    rw [map_sub,smul_sub,hr u hu v hv _ h₁ k hk,hr v hv u hu _ h₂ k hk,neg_sub]
  unfold phase at he
  rw [← mul_div_assoc] at he
  exact he

abbrev DiskField := Lp ℂ 2 (volume.restrict (Metric.closedBall (0:Plane) (1/4)))
def weight (k : ℝ) (j : ℕ) := (k/8)^j / (j.factorial : ℝ)

theorem weight_nonneg {k : ℝ} (hk : 0 ≤ k) (j : ℕ) : 0 ≤ weight k j := by
  unfold weight
  positivity

theorem weight_mono {k K : ℝ} (hk : 0 ≤ k) (hle : k ≤ K) (j : ℕ) :
    weight k j ≤ weight K j :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hle (by norm_num : (0:ℝ) ≤ 8)) _) (by positivity)

/-- Single-medium representation. The two incident columns may have
different phase conventions. The operator R maps the incident restriction
to the total restriction. B contains the far coefficient and the contrast.
No decay of measurements or relation between the two media is assumed. -/
structure DiskResponse (S : Set Medium) (F : Forward) (P : Projection) where
  C : ℝ
  pos : 0 < C
  φ : ℝ → ℕ → Bool → DiskField
  ψ : ℝ → ℕ → Bool → DiskField
  R : Medium → ℝ → DiskField →L[ℂ] DiskField
  B : Medium → ℝ → ℕ → ℕ → Bool → Bool →
    DiskField →L[ℂ] DiskField →L[ℂ] Pattern
  incident : ∀ k : ℝ, 1 ≤ k → ∀ j t,
    ‖φ k j t‖ ≤ C * weight k j ∧ ‖ψ k j t‖ ≤ C * weight k j
  total : ∀ u ∈ S, localized u → ∀ k : ℝ, 1 ≤ k → ‖R u k‖ ≤ C * (1+k)
  far : ∀ u ∈ S, localized u → ∀ k : ℝ, 1 ≤ k → ∀ i j s t,
    ‖B u k i j s t‖ ≤ C * (1+k)^((3:ℝ)/2)
  formula : ∀ u ∈ S, localized u → ∀ k : ℝ, 1 ≤ k → ∀ i j s t,
    P i j s t (F u k) = B u k i j s t (ψ k i s) (R u k (φ k j t))

variable {S : Set Medium} {F : Forward} {P : Projection}

theorem single_bound (d : DiskResponse S F P) {u : Medium} (hu : u ∈ S)
    (hl : localized u) {K k : ℝ} (hk : 1 ≤ k) (hle : k ≤ K)
    (i j : ℕ) (s t : Bool) :
    ‖P i j s t (F u k)‖ ≤ d.C^4 * (1+K)^((7:ℝ)/2) * (weight K i * weight K j) := by
  have hc := d.pos
  have h0 := zero_le_one.trans hk
  have hK := h0.trans hle
  have hw (n : ℕ) := weight_nonneg hK n
  have hp (n : ℕ) := mul_le_mul_of_nonneg_left (weight_mono h0 hle n) hc.le
  have hψ := (d.incident k hk i s).2.trans (hp i)
  have hφ := (d.incident k hk j t).1.trans (hp j)
  have ht := (d.total u hu hl k hk).trans
    (mul_le_mul_of_nonneg_left (show 1+k ≤ 1+K by linarith) hc.le)
  have hB := (d.far u hu hl k hk i j s t).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (show 1+k ≤ 1+K by linarith) (by norm_num)) hc.le)
  have hR := ((d.R u k).le_opNorm (d.φ k j t)).trans
    (mul_le_mul ht hφ (norm_nonneg _) (by positivity))
  rw [d.formula u hu hl k hk]
  have hL := ((d.B u k i j s t).le_opNorm (d.ψ k i s)).trans
    (mul_le_mul hB hψ (norm_nonneg _) (by positivity))
  refine (((d.B u k i j s t (d.ψ k i s)).le_opNorm _).trans
    (mul_le_mul hL hR (norm_nonneg _) ((norm_nonneg _).trans hL))).trans ?_
  have hpow : (1+K)^((3:ℝ)/2) * (1+K) ≤ (1+K)^((7:ℝ)/2) := by
    rw [← Real.rpow_add_one (by positivity : (1+K) ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc
    _ = (d.C^4 * ((1+K)^((3:ℝ)/2) * (1+K))) * (weight K i * weight K j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
      (mul_nonneg (hw i) (hw j))

theorem modal_of_response {l : ℕ} {β ε : ℝ}
    (recov : Reconstruction P) (hr : RotationLaw (smallClass l β ε) F P)
    (d : DiskResponse (smallClass l β ε) F P) : ModalInput F l β ε := by
  have hc := d.pos
  refine ⟨2*d.C^4,1,by positivity,zero_lt_one,?_⟩
  intro a ha ha' N hN u hu v hv hp hm K hK k hk
  refine ⟨project P (F u k - F v k),difference_covariant hr hu hv hN hk.1 hp hm,
    ?_,recov _⟩
  intro i j s t
  unfold project
  rw [map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add
    (single_bound d hu (supported hp) hk.1 hk.2 i j s t)
    (single_bound d hv (supported hm) hk.1 hk.2 i j s t)).trans_eq ?_)
  unfold weight
  rw [pow_add]
  ring

end Helmholtz.Simple.ModeEstimate
end
