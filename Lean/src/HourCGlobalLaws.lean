import HourCTrackScale

/-!
Ordinary calculus inputs used for the compact left amplitudes. All
symbol families in this interface are bounded in every fixed
seminorm. In particular there are no symbol losses, fractional
orders, cut parameters, recurrences or divided modes in the laws.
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

/-- [Z] Chapter 4, L² continuity on a fixed compact coordinate box. -/
def CalderonVaillancourt : Prop :=
  ∃ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ M : Model ℂ, M.Background → ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∀ (f : Full) (T : P1Off.Op X), CompactSymbol M f → LeftKernel s f T →
    ∀ D : ℝ, 0 ≤ D → GlobalBound j D f → ∀ x : X, ‖T x‖ ≤ C*D*‖x‖

/-- [Z] Chapters 4 and 8. Use constant order zero, with no
parameter-dependent growth. All operators use the same left convention. -/
structure GlobalLaws (A : Op ℂ LocalOp) : Prop where
  cv : CalderonVaillancourt
  support : ∀ {M : Model ℂ}, M.Background → ∀ {J : ℕ} {f : Window J → Full}
    {T : Operators J Directions X}, CompactFamily M f T →
    ∀ t : Track J, ∀ v : ℕ → X, Moderate t.h v →
    let y := fun i => T (t.pt i) (v i)
    Tail t.h y ∧ ∀ x : ℂ × ℂ, ‖x.1‖ ≤ 5/2 → x ∈ WF A t.h y →
      x.1 ∈ tsupport M.χ ∧ x ∈ WF A t.h v
  symbolic : ∀ {M : Model ℂ}, M.Background → ∀ {J : ℕ} {f : Window J → Full}
    {T : Operators J Directions X}, CompactFamily M f T →
    OrderZero M 0 T ∧ ∀ g : Window J → Full, (∀ w, Reads w (T w) (g w)) →
      ∀ t : Track J, SmallOn t (fun w y => evaluate (g w) y - evaluate (f w) y) univ
  compose : ∀ {M : Model ℂ}, M.Background → ∀ {J : ℕ} {T U : Operators J Directions X},
    OrderZero M 0 T → OrderZero M 0 U → OrderZero M 0 (fun w => (T w).comp (U w))
  negligible : ∀ {M : Model ℂ}, M.Background → ∀ {J : ℕ} {T : Operators J Directions X},
    OrderZero M 0 T → ∀ g : Window J → Full, (∀ w, Reads w (T w) (g w)) →
    ∀ t : Track J, ∀ v : ℕ → X, Moderate t.h v → Tail t.h v →
      (∀ x ∈ WF A t.h v, x.1 ∈ tsupport M.χ →
        ∃ V ∈ 𝓝 x, SmallOn t (fun w => evaluate (g w)) V) →
      Negligible t.h (fun i => T (t.pt i) (v i))
  differential : ∀ {M : Model ℂ}, M.Background → ∀ {J : ℕ} {f : Window J → Full}
    {T : Operators J Directions X}, CompactFamily M f T →
    ∃ U : Operators J Directions X, OrderZero M 0 U ∧
      ∀ w : Window J, ∀ x g : X, Graph M w.k⁻¹ x g →
      Graph M w.k⁻¹ (T w x) (T w g + w.k⁻¹ • U w x)

theorem compact_kernel_bound (cv : CalderonVaillancourt) (bg : M.Background)
    (hc : 0 < c) (J : ℕ) :
    KernelBound (diskJets M c) 0 (quantize (J := J) bg hc) := by
  obtain ⟨j,C,hC,h⟩ := cv
  obtain ⟨D,hD,k⟩ := extension_constant M (compact_cap hc) j
  refine ⟨j,C*D,by positivity,0,?_⟩
  intro w _ u r hr hu x
  have hh := h M bg w.k⁻¹ (inv_pos.mpr w.kpos) (inv_le_one_of_one_le₀ (window_k w))
    _ _ (amplitude_compact hc u) (amplitude_kernel bg hc w u)
    (D*r) (by positivity) (k r hr u hu) x
  rwa [pow_zero,mul_one,mul_assoc C D r]

theorem GlobalLaws.left (laws : GlobalLaws A) (bg : M.Background) (hc : 0 < c) (J : ℕ) :
    LeftBounds A bg hc J := by
  refine ⟨compact_kernel_bound laws.cv bg hc J,?_⟩
  intro l f hf m v hv t y
  have hf' := unit_family bg hc (normal_size hf)
  obtain ⟨h₁,h₂⟩ := laws.support bg hf' t _ (t.moderate (rescale_vector l hv))
  have he : (fun i => quantize bg hc (t.pt i) (normalRows l f (t.pt i))
      ((t.pt i).N^l • v (t.pt i))) = y := by
    funext i
    rw [map_smul,← LinearMap.smul_apply,restore_operator]
  rw [he] at h₁ h₂
  refine ⟨h₁,?_⟩
  intro x hx hw
  obtain ⟨hr,hs⟩ := h₂ x hx hw
  exact ⟨hr,wf_scale A t (fun i => v (t.pt i)) l hs⟩

theorem GlobalLaws.composition (laws : GlobalLaws A) (bg : M.Background)
    (ht : OrderZero M l T) (hu : OrderZero M m U) :
    OrderZero M (l+m) (fun w => (T w).comp (U w)) := by
  have hh := restored_order (laws.compose bg (normalized_order ht) (normalized_order hu)) (l+m)
  simpa only [restore_composition] using hh

theorem GlobalLaws.microlocal (laws : GlobalLaws A) (bg : M.Background)
    (ht : OrderZero M l T) (g : Window J → Full) (hr : ∀ w, Reads w (T w) (g w))
    (t : Track J) (z : ℕ → X) (hz : Moderate t.h z) (htail : Tail t.h z)
    (hm : ∀ x ∈ WF A t.h z, x.1 ∈ tsupport M.χ →
        ∃ V ∈ 𝓝 x, SmallOn t (fun w => evaluate (g w)) V) :
    Negligible t.h (fun i => T (t.pt i) (z i)) := by
  apply negligible_restore l t
  apply laws.negligible bg (normalized_order ht) (fun w => (w.N^l)⁻¹ • g w)
    (fun w => (hr w).smul _) t z hz htail
  intro x hx hd
  obtain ⟨V,hV,h⟩ := hm x hx hd
  exact ⟨V,hV,h.normalize l⟩

theorem GlobalLaws.quantized (laws : GlobalLaws A) (bg : M.Background) (hc : 0 < c)
    {f : Window J → Symbols M c} (hf : Size (diskJets M c) l 0 f) :
    OrderZero M l (fun w => quantize bg hc w (f w)) ∧
      ∀ g : Window J → Full, (∀ w, Reads w (quantize bg hc w (f w)) (g w)) →
      ∀ t : Track J, SmallOn t (fun w y => evaluate (g w) y - masked hc (f w) y) univ := by
  obtain ⟨hT,hg⟩ := laws.symbolic bg (unit_family bg hc (normal_size hf))
  constructor
  · simpa only [restore_operator] using restored_order hT l
  intro g hr t
  have he (w : Window J) : Reads w (quantize bg hc w (normalRows l f w))
      ((w.N^l)⁻¹ • g w) := by
    rw [normalRows,map_smul]
    exact (hr w).smul _
  have hh := (hg _ he t).restore l
  have hmask (w : Window J) (y : ℂ × ℂ) :
      w.N^l • evaluate (amplitudeFull hc (normalRows l f w)) y = masked hc (f w) y := by
    rw [amplitude_masked,masked,← mul_smul_comm,← value_smul,restore_rows,masked]
  have he' (w : Window J) (y : ℂ × ℂ) :
      w.N^l • evaluate ((w.N^l)⁻¹ • g w) y = evaluate (g w) y :=
    smul_inv_smul₀ (pow_pos w.pos _).ne' _
  simpa only [smul_sub,he',hmask] using hh

theorem GlobalLaws.symbols (laws : GlobalLaws A) : LeftSymbols A where
  compose := by intro M bg J l m T U ht hu; exact laws.composition bg ht hu
  amplitude := by intro M bg c hc J l f hf; exact laws.quantized bg hc hf
  negligible := by
    intro M bg J l T ht g hr t v hv ht' h
    exact laws.microlocal bg ht g hr t v hv ht' h

theorem graph_scale {s : ℝ} {x y : X} (h : Graph M s x y) (a : ℝ) :
    Graph M s (a • x) (a • y) := by
  intro i
  rw [inner_smul_right_eq_smul,inner_smul_right_eq_smul,h i]

theorem GlobalLaws.ordinary (laws : GlobalLaws A) : OrdinaryOrder := by
  intro M bg c hc J l f hf
  obtain ⟨U,hU,h⟩ := laws.differential bg (unit_family bg hc (normal_size hf))
  refine ⟨_,restored_order hU l,?_⟩
  intro w x g hx
  have hh := graph_scale (h w x g hx) (w.N^l)
  have hQ (y : X) : w.N^l • quantize bg hc w (normalRows l f w) y = quantize bg hc w (f w) y :=
    congrArg (fun R : P1Off.Op X => R y) (restore_operator bg hc l f w)
  rw [smul_add,smul_comm (w.N^l) w.k⁻¹,hQ,hQ] at hh
  exact hh

#print axioms compact_kernel_bound
#print axioms GlobalLaws.left
#print axioms GlobalLaws.symbols
#print axioms GlobalLaws.ordinary
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
