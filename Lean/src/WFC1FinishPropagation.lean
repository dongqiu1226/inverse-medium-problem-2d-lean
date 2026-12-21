import WFC1FinishRules

/-! From [Z], Sections 8.3–8.4 and Theorem 12.5 to the disk
local propagation principle. The ordinary theorem uses Fourier
samples and a real, nonstationary characteristic segment of a smooth
scalar symbol. The particular orbit is chosen only in the proof. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.PhysicalPropagation
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace

def principal (r : ℂ → ℝ) (x : ℂ × ℂ) := ‖x.2‖^2 - (1 + r x.1)
def field (r : ℂ → ℝ) (x : ℂ × ℂ) :=
  ((2:ℝ) • x.2,riesz ℂ (fderiv ℝ r x.1))

structure Equation (r : ℂ → ℝ) (hr : ContDiff ℝ ∞ r)
    (t : ℕ → ℝ) (u g : ℕ → Waves area) : Prop where
  positive : ∀ n, 0 < t n
  anti : StrictAnti t
  zero : Tendsto t atTop (𝓝 0)
  solution : Moderate t u
  source : Moderate t g
  weak : ∀ i, Weak insertTest (freeDifferential (t i))
    (pointwise area (positionValue r hr)) (u i) (g i)

def RegularPoint (r : ℂ → ℝ) (t : ℕ → ℝ) (g : ℕ → Waves area) (x : ℂ × ℂ) :=
  ‖x.1‖ < 4 ∧ principal r x = 0 ∧ x.2 ≠ 0 ∧ silent t g x

/-- Interior ellipticity and invariance of local smoothness along
a real bicharacteristic segment disjoint from the singular source. -/
structure InteriorTheory : Prop where
  elliptic : ∀ {r : ℂ → ℝ} {hr : ContDiff ℝ ∞ r} {t u g},
    Equation r hr t u g → ∀ x : ℂ × ℂ, ‖x.1‖ < 4 → principal r x ≠ 0 →
      silent t g x → silent t u x
  transport : ∀ {r : ℂ → ℝ} {hr : ContDiff ℝ ∞ r} {t u g},
    Equation r hr t u g → ∀ (γ : ℝ → ℂ × ℂ) (a b : ℝ), a ≤ b →
    (∀ s ∈ Icc a b, HasDerivAt γ (field r (γ s)) s) →
    (∀ s ∈ Icc a b, RegularPoint r t g (γ s)) →
      (silent t u (γ a) ↔ silent t u (γ b))

variable {A : Op ℂ LocalOp}

theorem InteriorTheory.principle (H : InteriorTheory) (loc : Localization A)
    (lee : LeeFlow (Phase ℂ)) : LocalPrinciple A lee := by
  intro M hp t ht ha hz u g hu hg he x hx h4 hsource
  have e : Equation M.r M.sr t u g := ⟨ht,ha,hz,hu,hg,he⟩
  have hsing : ¬ silent t u x := fun h => (loc t ht ha hz u hu x h4).mpr h hx
  have hg₀ := (loc t ht ha hz g hg x h4).mp hsource
  have hchar : M.Char x := by
    by_contra hn
    exact hsing (H.elliptic e x h4 (fun h => hn (sub_eq_zero.mp h)) hg₀)
  refine ⟨hchar,?_⟩
  let γ := fun s => M.frozen lee 1 0 s x
  have hinit : γ 0 = x := M.frozen_init lee 1 0 x
  have hv (s) : HasDerivAt γ (field M.r (γ s)) s := by
    simpa only [velocity,zero_smul,add_zero,field,γ] using M.frozen_ode lee 1 0 s x
  have hg₁ : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa only [hinit] using (hv 0).continuousAt.tendsto
  have hreg : ∀ᶠ s in 𝓝 (0:ℝ), RegularPoint M.r t g (γ s) := by
    filter_upwards [hg₁.eventually ((closed_WF A t g).isOpen_compl.mem_nhds hsource),
      hg₁.fst_nhds.norm.eventually (Iio_mem_nhds h4)] with s hs hs'
    have h₄ : ‖(γ s).1‖ < 4 := hs'
    have he : ‖(γ s).2‖^2 = 1 + M.r (γ s).1 := M.char_flow lee hchar s
    refine ⟨h₄,sub_eq_zero.mpr he,?_,(loc t ht ha hz g hg _ h₄).mp hs⟩
    intro h
    rw [h,norm_zero,zero_pow (by decide)] at he
    exact (hp _).ne he
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hreg
  have move (a b : ℝ) (hab : a ≤ b) (ha : |a| < δ) (hb : |b| < δ) :
      silent t u (γ a) ↔ silent t u (γ b) := by
    apply H.transport e γ a b hab (fun s _ => hv s)
    intro s hs
    apply hball
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
    exact ⟨(abs_lt.mp ha).1.trans_le hs.1,hs.2.trans_lt (abs_lt.mp hb).2⟩
  filter_upwards [hreg,Metric.ball_mem_nhds (0:ℝ) hδ] with s hs hb
  have h₀ : |(0:ℝ)| < δ := by simpa using hδ
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hb
  change γ s ∈ WF A t u
  by_contra hn
  have hq := (loc t ht ha hz u hu _ hs.1).mp hn
  have hq₀ : silent t u (γ 0) := by
    rcases le_total 0 s with h | h
    · exact (move _ _ h h₀ hb).mpr hq
    exact (move _ _ h hb h₀).mp hq
  exact hsing (by rwa [hinit] at hq₀)

#print axioms InteriorTheory.principle
end Helmholtz.Instability.P1HS.Cone.PhysicalPropagation
end
