import HourCLeftDerivative

/-!
Control at fibre infinity. Ordinary wavefront sets in finite phase
space alone would miss families escaping to infinite momentum. We
retain a separate weighted Fourier tail along each sampling sequence,
as required at lines 2317 and 2329 of the paper.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.Strip
open RigidStrip (medium Margin Optics select)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Only interior tests occur. The closed support has positive
distance to the boundary, as needed for interior ellipticity. -/
def Tail (t : ℕ → ℝ) (v : ℕ → X) :=
  ∀ φ : C(ℂ,ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0:ℂ) 4 →
    ∃ R : ℝ, ∀ d : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ ξ : ℂ, R ≤ ‖ξ‖ →
      ‖Cone.sample φ (t i) ξ (v i)‖ * (1+‖ξ‖)^d ≤ C*t i^d

variable {t : ℕ → ℝ} {v u : ℕ → X}

theorem tail_zero (t : ℕ → ℝ) : Tail t (fun _ => 0) := by
  intro φ _ _ _
  exact ⟨1,fun _ => ⟨0,Eventually.of_forall (fun _ _ _ => by simp [Cone.sample])⟩⟩

theorem Tail.add (hu : Tail t u) (hv : Tail t v) : Tail t (fun i => u i+v i) := by
  intro φ hφ hc hs
  obtain ⟨R,h⟩ := hu φ hφ hc hs
  obtain ⟨S,g⟩ := hv φ hφ hc hs
  refine ⟨max R S,?_⟩
  intro d
  obtain ⟨C,hC⟩ := h d
  obtain ⟨D,hD⟩ := g d
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with i hi hj
  intro ξ hξ
  rw [Cone.sample,inner_add_right,add_mul]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans ?_
  rw [add_mul]
  exact add_le_add (hi _ (max_le_iff.mp hξ).1) (hj _ (max_le_iff.mp hξ).2)

theorem Tail.neg (hu : Tail t u) : Tail t (fun i => -u i) := by
  intro φ hφ hc hs
  obtain ⟨R,h⟩ := hu φ hφ hc hs
  refine ⟨R,?_⟩
  intro d
  obtain ⟨C,hC⟩ := h d
  refine ⟨C,hC.mono ?_⟩
  intro i hi ξ hξ
  rw [Cone.sample,inner_neg_right,norm_neg]
  exact hi ξ hξ

theorem Tail.sub (hu : Tail t u) (hv : Tail t v) : Tail t (fun i => u i-v i) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem Tail.base (M : Model ℂ) (ht : ∀ i, 0 < t i) (hu : Tail t u) :
    Tail t (fun i => multiply (halfEnvelope M) (u i)) := by
  intro φ hφ hc hs
  have h₁ : ContDiff ℝ ∞ (φ * envelope M : C(ℂ,ℝ)) := hφ.mul M.sc
  have h₂ : HasCompactSupport (φ * envelope M : C(ℂ,ℝ)) := hc.mul_right
  have h₃ : tsupport (φ * envelope M : C(ℂ,ℝ)) ⊆ Metric.ball (0:ℂ) 4 :=
    (tsupport_mul_subset_left (f:=(φ : ℂ → ℝ)) (g:=(envelope M : ℂ → ℝ))).trans hs
  obtain ⟨R,H⟩ := hu _ h₁ h₂ h₃
  refine ⟨R,?_⟩
  intro d
  obtain ⟨C,hC⟩ := H d
  refine ⟨‖(2:ℂ)⁻¹‖*C,hC.mono ?_⟩
  intro i hi ξ hξ
  have h := sample_shift M (ht i) 0 ξ φ (u i)
  simp only [offset,mul_zero,zero_smul,neg_zero,add_zero,← two_mul] at h
  have he := mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h
  dsimp only
  rw [half_apply,Cone.sample,inner_smul_right,norm_mul]
  change ‖(2:ℂ)⁻¹‖*‖Cone.sample φ (t i) ξ (waveOp area coordinates M 0 (u i))‖*_ ≤ _
  rw [he,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hi ξ hξ) (norm_nonneg _)

variable {A : Op ℂ LocalOp}

/-- [Z] Chapters 8 and 12. Local elliptic regularity at fibre infinity,
and compact momentum symbols applied to moderate sequences. The
source also needs its own tail bound. -/
structure InfinityPrinciple (A : Op ℂ LocalOp) : Prop where
  elliptic : ∀ M : Model ℂ, M.Background → ∀ t : ℕ → ℝ,
    (∀ i, 0 < t i) → StrictAnti t → Tendsto t atTop (𝓝 0) →
    ∀ v g : ℕ → X, Moderate t v → Moderate t g →
    (∀ i, Weak insertTest (freeDifferential (t i)) (baseOp area coordinates M) (v i) (g i)) →
    Tail t g → Tail t v
  compact : ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → StrictAnti t → Tendsto t atTop (𝓝 0) →
    ∀ v : ℕ → X, Moderate t v → ∀ a : Slice ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
    Tail t (fun i => realOp A (t i) a (v i))

variable {J r p l : ℕ} {h : LensData r p} {δ : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)}

def Prepared (h : LensData r p) (δ : ℝ) (A : Op ℂ LocalOp)
    (l : ℕ) (v : Window J → X) :=
  Admissible h δ A l v ∧ ∀ t : Track J, Tail t.h (fun i => v (t.pt i))

theorem prepared_initial (o : Optics F A lee B) (cut : UnitCutoff A)
    (inf : InfinityPrinciple A) (d : Margin h δ) :
    Prepared h δ A J
      (diskChannel (medium h) F A (select δ) (physicalP (J := J) (medium h))).u := by
  refine ⟨admissible_initial o cut d,?_⟩
  intro t
  have data := data_of_optics o h
  let v := fun w : Window J => total (medium h) (F w.k) w.k⁻¹ w.aux.2
  have hv : Moderate t.h (fun i => v (t.pt i)) := t.moderate (total_size data)
  have hz : Moderate t.h (fun _ => (0:X)) :=
    ⟨0,0,le_rfl,Eventually.of_forall (fun i => by simp)⟩
  have htot := inf.elliptic (medium h) data.bg t.h t.mesh.pos t.anti t.mesh.zero _ _ hv hz
    (fun i => total_weak (medium h) data.bg data.support (t.mesh.pos i) (t.mesh.upper i)
      (data.gps _ (window_k (t.pt i))) data.normal data.fundamental
      (data.represents _ (window_k (t.pt i))) _) (tail_zero _)
  have hcut (rev : Bool) := inf.compact t.h t.mesh.pos t.anti t.mesh.zero _ hv (select δ rev)
    (RigidStrip.select_smooth d.pos rev) (RigidStrip.select_compact δ rev)
  exact htot.sub ((hcut false).add (hcut true))

#print axioms Tail.base
#print axioms prepared_initial
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
