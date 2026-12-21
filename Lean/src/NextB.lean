import PairRegimes

/- Section 5, 2136–2144. Parameterize a chord by affine time.
   A single squared envelope of mass O(1/N) handles both perturbations. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Helmholtz.Data Helmholtz.Simple Set Filter MeasureTheory
open Helmholtz.Concentration.P1S5Geometry
open Helmholtz.P1ChordArea (Pair)
open Helmholtz.Concentration.Lines.Endpoint (circlePoint)
open Helmholtz.Interfaces.RayCompactness (boundaryMeasure)
open Helmholtz.Interfaces.RayForms (boundary_finite)
set_option maxHeartbeats 1800000

def chordTerm (B N m a : ℝ) (f : Plane → ℝ) (x : Pair) :=
  let p := circlePoint B x.1
  let q := circlePoint B x.2
  a*N^(-m) * ‖q-p‖ * ∫ t in (0:ℝ)..1, f ((1-t) • p + t • q)

/-- In the localized case the envelope is an indicator. No pointwise
bound on its exceptional chord set is lost by taking the L² norm. -/
theorem envelope_of_set {μ : Measure Pair} {s : Set Pair} (hs : MeasurableSet s)
    (hf : μ s ≠ ⊤) :
    Integrable (fun x => (s.indicator (fun _ => (1:ℝ)) x)^2) μ ∧
    (∫ x, (s.indicator (fun _ => (1:ℝ)) x)^2 ∂μ) = μ.real s := by
  have eq : (fun x => (s.indicator (fun _ => (1:ℝ)) x)^2) =
      s.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [eq,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  exact ⟨(integrable_indicator_iff hs).mpr (integrableOn_const hf),rfl⟩

structure ChordProfile (B N m j a C : ℝ) (f : Plane → ℝ) (u v : Helmholtz.Data.Medium) where
  envelope : Pair → ℝ
  A : ℝ
  D : ℝ
  V : ℝ
  hA : 0 ≤ A
  hD : 0 ≤ D
  hV : 0 ≤ V
  size : max (twoSize u) (twoSize v) ≤ C*a*N^(2-m)
  line : ∀ᵐ x ∂observedMeasure B,
    |chordTerm B N m a f x| ≤ A*a*N^(-(m+j))*envelope x
  shift : ∀ᵐ x ∂observedMeasure B,
    |(arcDistance B u x - arcDistance B v x) - chordTerm B N m a f x| ≤ D*N^(2-2*m)
  integrable : Integrable (fun x => envelope x ^ 2) (observedMeasure B)
  mass : (∫ x, envelope x ^ 2 ∂observedMeasure B) ≤ V/N
  lineCost : 2*A^2*V ≤ C^2
  shiftCost : 2*D^2*(observedMeasure B).real univ ≤ C^2

theorem high_from_chord {B N m j a C k : ℝ} {f : Plane → ℝ} {u v : Helmholtz.Data.Medium}
    (hB : 0 < B) (hn : 0 < N) (ha : 0 < a) (hc : 0 ≤ C) (hk : 0 ≤ k)
    (p : ChordProfile B N m j a C f u v) :
    Real.sqrt (clippedEnergy (observedMeasure B) (arcDistance B) u v k) ≤
      k * (C*a*N^(-(m+j)-1/2) + C*N^(2-2*m)) := by
  let μ := observedMeasure B
  letI : IsFiniteMeasure (boundaryMeasure B) := boundary_finite B
  letI : IsFiniteMeasure μ := by unfold μ observedMeasure; infer_instance
  let X := p.A*a*N^(-(m+j))
  let Y := p.D*N^(2-2*m)
  let U := C*a*N^(-(m+j)-1/2)
  let V := C*N^(2-2*m)
  have hi := p.integrable.const_mul (2*X^2)
  have hj : Integrable (fun _ : Pair => 2*Y^2) μ := integrable_const _
  have bound : clippedEnergy μ (arcDistance B) u v k ≤
      ∫ x, k^2 * (2*X^2*p.envelope x^2 + 2*Y^2) ∂μ := by
    have hfi : Integrable (fun x => (min 1 (k * |arcDistance B u x - arcDistance B v x|))^2) μ :=
      (arc_integrable hB u v hk).integrableOn
    apply integral_mono_ae hfi ((hi.add hj).const_mul (k^2))
    filter_upwards [p.line,p.shift] with x hl hs
    let w := arcDistance B u x - arcDistance B v x
    have hw : |w| ≤ X*p.envelope x + Y := by
      have ht := abs_add_le (chordTerm B N m a f x) (w - chordTerm B N m a f x)
      rw [show chordTerm B N m a f x + (w - chordTerm B N m a f x) = w by ring] at ht
      exact ht.trans (add_le_add hl hs)
    have hm : min 1 (k*|w|) ≤ k*(X*p.envelope x + Y) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hw hk)
    refine (pow_le_pow_left₀ (le_min zero_le_one (mul_nonneg hk (abs_nonneg _))) hm 2).trans ?_
    rw [mul_pow]
    simp only [Pi.add_apply]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (X*p.envelope x-Y)]) (sq_nonneg k)
  rw [integral_const_mul, integral_add hi hj, integral_const_mul,integral_const,smul_eq_mul] at bound
  have hX : 2*X^2*(∫ x, p.envelope x^2 ∂μ) ≤ U^2 := by
    refine (mul_le_mul_of_nonneg_left p.mass (by positivity : 0 ≤ 2*X^2)).trans ?_
    have e : (N^(-(m+j)-1/2)) ^ 2 = (N^(-(m+j)))^2 / N := by
      rw [Real.rpow_sub hn,div_pow,show (N^((1:ℝ)/2))^2 = N by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hn.le]]
    unfold U
    rw [mul_pow (C*a),e]
    calc
      _ = (2*p.A^2*p.V) * (a^2*((N^(-(m+j)))^2/N)) := by unfold X; ring
      _ ≤ C^2 * (a^2*((N^(-(m+j)))^2/N)) :=
        mul_le_mul_of_nonneg_right p.lineCost (by positivity)
      _ = _ := by ring
  have hY : μ.real univ * (2*Y^2) ≤ V^2 := by
    calc
      _ = (2*p.D^2*μ.real univ) * (N^(2-2*m))^2 := by unfold Y; ring
      _ ≤ C^2*(N^(2-2*m))^2 := mul_le_mul_of_nonneg_right p.shiftCost (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,bound.trans ?_⟩
  rw [mul_pow k]
  exact mul_le_mul_of_nonneg_left ((add_le_add hX hY).trans
    (by nlinarith [mul_nonneg hU hV])) (sq_nonneg k)

def ResponseAndChords (F : Forward) (S : Set Helmholtz.Data.Medium) (f : Plane → ℝ)
    (B m j a C K N : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u.n = signed f N a m → v.n = signed f N (-a) m →
    ∀ k ∈ Helmholtz.Data.band K,
    (K ≤ N^((m+j+1)/2) → ∃ z : Pattern,
      ‖z‖ ≤ C*a*(k*N^(-(m+j)-1/2)) ∧
      ‖F u k - F v k - z‖ ≤ C*a^2*(k^((5:ℝ)/2)*N^(-2*m-2*j))) ∧
    (N^((m+j+1)/2) < K → Nonempty (ChordProfile B N m j a C f u v))

theorem regimes_of_chords {F : Forward} {S : Set Helmholtz.Data.Medium} {f : Plane → ℝ}
    {B m j a C K N : ℝ} (hB : 0 < B) (hc : 0 ≤ C) (ha : 0 < a) (hK : 2 ≤ K)
    (hn : 0 < N) (h : ResponseAndChords F S f B m j a C K N) :
    Regimes F S f B m j a C K N := by
  intro u hu v hv hs ht k hk
  obtain ⟨lo,hi⟩ := h u hu v hv hs ht k hk
  refine ⟨lo,?_⟩
  intro hlarge
  obtain ⟨p⟩ := hi hlarge
  have hkl : K/2 ≤ k := hk.1
  exact ⟨p.size,high_from_chord hB hn ha hc (by linarith) p⟩

def ResponseFamilies (B C : ℝ) (F : Forward) (l : ℕ) (β ε : ℝ) : Prop :=
  let m := (l:ℝ)+β
  let S := smallClass l β ε
  ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
    ∃ X : ℝ, ∀ᶠ K : ℝ in atTop, ∀ N : ℝ, X ≤ N → N ≤ K/8 →
      ResponseAndChords F S (oscillatory N) B m 0 a C K N ∧
      ResponseAndChords F S (localized N) B m 1 a C K N

theorem profiles_of_chords {l : ℕ} {B C β ε : ℝ} {F : Forward}
    (hB : 0 < B) (hc : 0 ≤ C)
    (data : ResponseFamilies B C F l β ε) : ProfileEstimates B C F l β ε := by
  obtain ⟨b,hb,H⟩ := data
  refine ⟨b,hb,?_⟩
  intro a ha hab
  obtain ⟨X,hX⟩ := H a ha hab
  refine ⟨max 1 X,?_⟩
  filter_upwards [hX,eventually_ge_atTop (2:ℝ)] with K h hk
  intro N hn hN
  obtain ⟨hp,hx⟩ := max_le_iff.mp hn
  obtain ⟨h0,h1⟩ := h N hx hN
  exact ⟨regimes_of_chords hB hc ha hk (zero_lt_one.trans_le hp) h0,
    regimes_of_chords hB hc ha hk (zero_lt_one.trans_le hp) h1⟩
end Helmholtz.P1S5Flow.Perturb
end
