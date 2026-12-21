import HourCDomains
import Helmholtz.P1S6UniformPaths

/-!
Transparent interfaces for ordinary left calculus. On plane waves,
the full symbol of a compact amplitude is its left value modulo a
rapid remainder, since the right spatial mask is identically one
near the output patch. In checking pseudolocality we use the actual
full symbol, not an expression for the operator in the recursion.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open Helmholtz.Instability.Strip
open RigidStrip (medium Margin Optics select)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {J r p l m : ℕ} {h : LensData r p} {δ c : ℝ}
    {F : ℝ → DiskOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)} {A : Op ℂ LocalOp}
    {M : Model ℂ} {bg : M.Background} {hc : 0 < c}
    {T U : Operators J Directions X} {v u : Window J → X}

theorem rapid_of_tracks (hv : ∀ t : Track J, Negligible t.h (fun i => v (t.pt i))) :
    Rapid v := by
  intro s
  obtain ⟨C,hC,h⟩ := uniform_rapid (fun w : Window J => w.N) (fun w => w.k⁻¹) v
    (fun w => w.large) (fun w => inv_pos.mpr w.kpos)
    (fun w => by simpa only [one_div] using one_div_le_one_div_of_le (pow_pos w.pos 2) w.lo) (fun f ha hl _ _ => hv ⟨f,hl,ha⟩) s
  have hC' := zero_le_one.trans hC
  refine ⟨C,hC',C,?_⟩
  intro w hw
  refine (h w hw).trans (mul_le_mul_of_nonneg_left ?_ hC')
  rw [RealWindow.weight,pow_zero,one_div,inv_pow]
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos w.pos s) (pow_le_pow_left₀ w.pos.le w.mid s)

def evaluate (g : Full) (y : ℂ × ℂ) := g (baseAt y.1 y.2.re,y.2.im)

def SmallOn (t : Track J) (f : Window J → ℂ × ℂ → ℂ) (V : Set (ℂ × ℂ)) :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ y ∈ V, ‖f (t.pt i) y‖ ≤ C*t.h i^d

def masked (hc : 0 < c) (u : Symbols M c) (y : ℂ × ℂ) :=
  ((RigidStrip.posCap y.1 * gate hc y.2:ℝ):ℂ) * RealWindow.Symbol.value u y.1 y.2

theorem Reads.sub {w : Window J} {T U : P1Off.Op X} {f g : Full}
    (h : Reads w T f) (k : Reads w U g) : Reads w (T-U) (f-g) := by
  intro ζ
  obtain ⟨a,ha,h₁⟩ := h ζ
  obtain ⟨b,hb,h₂⟩ := k ζ
  refine ⟨sumTest a (scaleTest (-1) b),?_,?_⟩
  · rw [insert_sum,insert_scale,ha,hb,LinearMap.sub_apply,neg_one_smul,sub_eq_add_neg]
  intro z
  change a.val z + (-1)*b.val z = _
  rw [h₁,h₂,Pi.sub_apply,mul_sub,neg_one_mul,sub_eq_add_neg]

/-- [Z] Chapters 4 and 8. Ordinary composition, left symbols of
compact amplitudes, and the empty microsupport criterion. -/
structure LeftSymbols (A : Op ℂ LocalOp) : Prop where
  compose : ∀ {M : Model ℂ}, M.Background → ∀ {J l m : ℕ} {T U : Operators J Directions X},
    OrderZero M l T → OrderZero M m U →
    OrderZero M (l+m) (fun w => (T w).comp (U w))
  amplitude : ∀ {M : Model ℂ} (bg : M.Background) {c : ℝ} (hc : 0 < c)
    {J l : ℕ} {f : Window J → Symbols M c}, Size (diskJets M c) l 0 f →
    OrderZero M l (fun w => quantize bg hc w (f w)) ∧
      ∀ g : Window J → Full, (∀ w, Reads w (quantize bg hc w (f w)) (g w)) →
      ∀ t : Track J, SmallOn t (fun w y => evaluate (g w) y - masked hc (f w) y) univ
  negligible : ∀ {M : Model ℂ}, M.Background → ∀ {J l : ℕ} {T : Operators J Directions X},
    OrderZero M l T → ∀ g : Window J → Full, (∀ w, Reads w (T w) (g w)) →
    ∀ t : Track J, ∀ v : ℕ → X, Moderate t.h v → Tail t.h v →
      (∀ x ∈ WF A t.h v, x.1 ∈ tsupport M.χ →
        ∃ V ∈ 𝓝 x, SmallOn t (fun w => evaluate (g w)) V) →
      Negligible t.h (fun i => T (t.pt i) (v i))

theorem generated_order (laws : LeftSymbols A)
    (g : Generated M (diskJets M c) (quantize bg hc) l T) :
    OrderZero M l T := by
  induction g with
  | base => exact order_base bg
  | zero l => exact order_zero bg l
  | symbol l f hf => exact (laws.amplitude bg hc hf).1
  | add _ _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | sub _ _ _ _ _ h₁ h₂ => exact h₁.sub h₂
  | mul _ _ _ _ _ _ h₁ h₂ => exact laws.compose bg h₁ h₂

theorem masked_at {w : Window J} {U : P1Off.Op X} {g : Full} (hc : 0 < c)
    (hl : Lives (tsupport M.χ) g) (hr : Reads w U g) (y : ℂ × ℂ)
    (hy : RigidStrip.posCap y.1 * gate hc y.2 = 1) :
    masked hc (extract M c w U) y = evaluate g y := by
  have he : y.2.im ∈ zone c 3 := by
    by_contra hn
    rw [(gate_dead hc hn).self_of_nhds,mul_zero] at hy
    exact zero_ne_one hy
  rw [masked,hy,Complex.ofReal_one,one_mul,extract_eq c hl hr,clipped_value _ _ _ _ he]
  rfl

theorem reconstructed (d : Margin h δ) (laws : LeftSymbols A)
    (hT : OrderZero (medium h) l T) (hv : Prepared h δ A m v) :
    Rapid (fun w => quantize (disk_margin h).1 (Real.sqrt_pos.mpr d.pos) w
      (extract (medium h) (Real.sqrt δ) w (T w)) (v w) - T w (v w)) := by
  let bg := (disk_margin h).1
  let hc := Real.sqrt_pos.mpr d.pos
  let f := fun w => extract (medium h) (Real.sqrt δ) w (T w)
  have hf : Size (diskJets (medium h) (Real.sqrt δ)) l 0 f := hT.extraction _
  obtain ⟨hQ,hm⟩ := laws.amplitude bg hc hf
  have hD := hQ.sub hT
  obtain ⟨_,g,_,hg,_⟩ := hQ
  obtain ⟨_,a,ha,hr,_⟩ := hT
  apply rapid_of_tracks
  intro t
  apply laws.negligible bg hD (fun w => g w - a w) (fun w => (hg w).sub (hr w)) t
    (fun i => v (t.pt i)) (t.moderate hv.1.1) (hv.2 t)
  intro x hx hz
  let V := {y : ℂ × ℂ | RigidStrip.posCap y.1 * gate hc y.2 = 1}
  refine ⟨V,full_on_input d hv.1 t x hx hz,?_⟩
  intro n
  obtain ⟨C,hC⟩ := hm g hg t n
  refine ⟨C,hC.mono ?_⟩
  intro i hi y hy
  have he := hi y (mem_univ _)
  dsimp only [f] at he
  rw [masked_at hc (ha _) (hr _) y hy] at he
  exact he

#print axioms rapid_of_tracks
#print axioms generated_order
#print axioms reconstructed
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
