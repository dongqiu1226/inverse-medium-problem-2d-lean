import Helmholtz.P1S4Triple
import Helmholtz.P1Band

/-! Lemma 4.7, lines 1174–1197, C. Uniform geometric gap, followed
by arbitrary polynomial losses and integration over the finite time,
energy and box-index measure. The output belongs to physical L². -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Path
open Helmholtz.P1S4Frequency Helmholtz.P1S4Integral Helmholtz.P1S4Mass
open Helmholtz.P1S4Triple
namespace Helmholtz.P1S4LowLow

/-- A single cell contribution. The two lower-dimensional factors
are the physical first and second spectral kernels. The middle kernel
is the one-sided propagator. -/
structure Cell (Z B : Set Phase) (T : ℝ) (Φ : Flow)
    (r h ρ ε δ U G Q V : ℝ) (q v : Field) where
  z : Phase
  t : Times
  w : Ends
  Ψ : Fin 3 → Flow
  inside : (z,t,w) ∈ trials Z B T
  out₁ : dist (w 0) z ≤ r
  out₂ : dist (w 4) z ≤ r
  space₁ : dist (w 1).1 (w 2).1 ≤ r
  space₂ : dist (w 3).1 (w 5).1 ≤ r
  converge : ∀ j u, |u| ≤ T → ∀ p ∈ B, dist (Φ u p) (Ψ j u p) ≤ r
  L : Field
  N : Field
  K : Kernel
  kernels : KernelBounds L N K U
  missed : MissBounds L N K Ψ t w r G
  spectral : Spectra L N K U h ρ w
  multiplier₁ : Mass q ((2*ε+δ)/h) U G Q
  multiplier₂ : Mass v ((2*ε+δ)/h) U G V
  coefficient : ℂ
  size : ‖coefficient‖ ≤ U

def value {Z B : Set Phase} {T : ℝ} {Φ : Flow}
    {r h ρ ε δ U G Q V : ℝ} {q v : Field}
    (c : Cell Z B T Φ r h ρ ε δ U G Q V q v) : ℂ :=
  c.coefficient * term c.L c.N c.K q v

theorem uniform (Φ : Flow) (n : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {Z B : Set Phase} (T : ℝ) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / n (Φ u z).1 = E) :
    ∃ r : ℝ, 0 < r ∧ ∀ h ρ ε δ U G Q V : ℝ, 0 < h →
      2*ρ + 2*Real.pi*(2*ε+δ) ≤ r → 0 ≤ U → 0 ≤ G →
      ∀ q v : Field, ∀ c : Cell Z B T Φ r h ρ ε δ U G Q V q v,
      ‖value c‖ ≤ U^5 * G * Q * V := by
  obtain ⟨r,hr,alt⟩ := alternatives Φ n hΦ hadd hrev T hz hb he
  refine ⟨r,hr,?_⟩
  intro h ρ ε δ U G Q V hh hs hu hg q v c
  have H := alt c.z c.t c.w c.inside c.out₁ c.out₂ c.space₁ c.space₂ c.Ψ c.converge h ρ ε δ hh hs
  have hterm := bound hu hg c.multiplier₁ c.multiplier₂ c.kernels c.missed c.spectral H
  rw [value,norm_mul]
  exact (mul_le_mul c.size hterm (norm_nonneg _) hu).trans_eq (by ring)

theorem output {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {S : Set Plane} (hs : IsCompact S) (f : Signal) (g : Plane → α → ℂ)
    (hrep : ∀ᵐ x ∂volume, f x = S.indicator (fun y => ∫ a, g y a ∂μ) x)
    {C : ℝ} (hc : 0 ≤ C) (hg : ∀ᵐ x ∂volume.restrict S,
      Integrable (g x) μ ∧ ∀ᵐ a ∂μ, ‖g x a‖ ≤ C) :
    ‖f‖ ≤ Real.sqrt (volume.real S) * μ.real Set.univ * C := by
  have hpoint : ∀ᵐ x ∂volume, ‖f x‖^2 ≤
      S.indicator (fun _ => (μ.real Set.univ*C)^2) x := by
    filter_upwards [hrep,(ae_restrict_iff' hs.measurableSet).mp hg] with x hx hgi
    rw [hx]
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa only [integral_const,smul_eq_mul] using
        integral_mono_ae (hgi h).1.norm (integrable_const (C:ℝ)) (hgi h).2
    · simp [h]
  have hi : Integrable (S.indicator (fun _ => (μ.real Set.univ*C)^2)) volume :=
    (integrable_indicator_iff hs.measurableSet).mpr (integrableOn_const hs.measure_lt_top.ne)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [signal_energy]
  refine (integral_mono_ae (Lp.memLp f).norm.integrable_sq hi hpoint).trans_eq ?_
  rw [integral_indicator hs.measurableSet,setIntegral_const,smul_eq_mul,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

def order (M : ℝ) (p : ℕ) : ℕ := ⌈M⌉₊ + 5*p

theorem losses {h A D : ℝ} (hh : 0 < h) (hone : h ≤ 1)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (p : ℕ) (M : ℝ) :
    (A*(h^p)⁻¹)^5 * (D*h^(order M p)) ≤ A^5*D*h^M := by
  have hpow := Real.rpow_le_rpow_of_exponent_ge hh hone (Nat.le_ceil M)
  rw [Real.rpow_natCast] at hpow
  calc
    _ = A^5*D*h^⌈M⌉₊ := by
      rw [order,pow_add,mul_comm 5 p,pow_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem rapid (Φ : Flow) (n : Point → ℝ)
    (hΦ : Continuous (Function.uncurry Φ))
    (hadd : ∀ s r x, Φ s (Φ r x) = Φ (s+r) x)
    (hrev : ∀ s x, Φ s (flip x) = flip (Φ (-s) x))
    {Z B : Set Phase} (T : ℝ) (hz : IsCompact Z) (hb : IsCompact B)
    (he : ∀ z ∈ Z, ∃ E : ℝ, 0 < E ∧ ∀ u, ‖(Φ u z).2‖^2 / n (Φ u z).1 = E)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {S : Set Plane} (hs : IsCompact S) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ ε δ : ℝ, 2*ρ + 2*Real.pi*(2*ε+δ) ≤ r →
      ∀ (p : ℕ) (M A D Q : ℝ), 0 ≤ A → 0 ≤ D → 0 ≤ Q →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (q v : Field) (u f : Signal) (g : Plane → α → ℂ),
      (∀ᵐ x ∂volume, f x = S.indicator (fun y => ∫ a, g y a ∂μ) x) →
      (∀ᵐ x ∂volume.restrict S, Integrable (g x) μ ∧ ∀ᵐ a ∂μ,
        ∃ c : Cell Z B T Φ r h ρ ε δ (A*(h^p)⁻¹) (D*h^(order M p)) Q ‖u‖ q v,
        g x a = value c) →
      ‖f‖ ≤ (Real.sqrt (volume.real S) * μ.real Set.univ * A^5 * D * Q) * h^M * ‖u‖ := by
  obtain ⟨r,hr,hunif⟩ := uniform Φ n hΦ hadd hrev T hz hb he
  refine ⟨r,hr,?_⟩
  intro ρ ε δ hsmall p M A D Q ha hd hq h hh hone q v u f g hrep hg
  have hp : ∀ᵐ x ∂volume.restrict S,
      Integrable (g x) μ ∧ ∀ᵐ a ∂μ, ‖g x a‖ ≤ A^5*D*h^M*Q*‖u‖ := by
    filter_upwards [hg] with x hx
    refine ⟨hx.1,?_⟩
    filter_upwards [hx.2] with a hw
    obtain ⟨c,hc⟩ := hw
    rw [hc]
    exact (hunif h ρ ε δ _ _ _ _ hh hsmall (by positivity) (by positivity) q v c).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (losses hh hone ha hd p M) hq)
        (norm_nonneg _))
  exact (output μ hs f g hrep (C:=A^5*D*h^M*Q*‖u‖) (by positivity) hp).trans_eq (by ring)

#print axioms rapid
#print axioms uniform
#print axioms output
#print axioms losses
end Helmholtz.P1S4LowLow
end
