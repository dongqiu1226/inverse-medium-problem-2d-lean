import HourCResponse

/-!
The lower-order step is now determined by the ordinary commutator.
Its action is linear even on individual chart entries without bounds.
We derive all shifted weight estimates by rescaling the input family.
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

variable {w : Window J} {D E : P1Off.Op X}

theorem Reads.add {f g : Full} (h : Reads w D f) (k : Reads w E g) :
    Reads w (D+E) (f+g) := by
  intro ζ
  obtain ⟨a,ha,h₁⟩ := h ζ
  obtain ⟨b,hb,h₂⟩ := k ζ
  refine ⟨sumTest a b,by rw [insert_sum,ha,hb,LinearMap.add_apply],?_⟩
  intro z
  change a.val z + b.val z = _
  rw [h₁,h₂,Pi.add_apply,mul_add]

theorem Reads.smul {f : Full} (h : Reads w D f) (s : ℝ) : Reads w (s • D) (s • f) := by
  intro ζ
  obtain ⟨a,ha,h₁⟩ := h ζ
  refine ⟨scaleTest (s:ℂ) a,?_,?_⟩
  have hscale (b : ℝ) (v : X) : (b:ℂ) • v = b • v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (b:ℂ) v, Lp.coeFn_smul b v] with z hc hr
    rw [hc,hr,Pi.smul_apply,Pi.smul_apply,Complex.coe_smul]
  · rw [insert_scale,ha,hscale,LinearMap.smul_apply]
  intro z
  change (s:ℂ) * a.val z = _
  rw [h₁,Pi.smul_apply,Complex.real_smul,mul_left_comm]

theorem extract_add (c : ℝ) (h : Readable M w D) (k : Readable M w E) :
    extract M c w (D+E) = extract M c w D + extract M c w E := by
  obtain ⟨f,hf,hr⟩ := h
  obtain ⟨g,hg,hq⟩ := k
  have hu : Lives (tsupport M.χ) (f+g) :=
    ⟨hf.1.add hg.1,fun x hx => by rw [Pi.add_apply,hf.2 x hx,hg.2 x hx,zero_add]⟩
  rw [extract_eq c hu (hr.add hq),extract_eq c hf hr,extract_eq c hg hq]
  apply value_ext
  intro z ζ hζ
  rw [value_add,clipped_value _ _ _ _ hζ,clipped_value _ _ _ _ hζ,clipped_value _ _ _ _ hζ]
  rfl

theorem extract_smul (c s : ℝ) (h : Readable M w D) :
    extract M c w (s • D) = s • extract M c w D := by
  obtain ⟨f,hf,hr⟩ := h
  have hu : Lives (tsupport M.χ) (s • f) :=
    ⟨contDiff_const.smul hf.1,fun x hx => by rw [Pi.smul_apply,hf.2 x hx,smul_zero]⟩
  rw [extract_eq c hu (hr.smul s),extract_eq c hf hr]
  apply value_ext
  intro z ζ hζ
  rw [value_smul,clipped_value _ _ _ _ hζ,clipped_value _ _ _ _ hζ]
  rfl

variable (ord : OrdinaryOrder) (data : BackgroundData M F B)

def ordinary (hc : 0 < c) (w : Window J) : Symbols M c →ₗ[ℝ] Symbols M c where
  toFun a := extract M c w (response ord data.bg hc w a)
  map_add' a b := by
    rw [Responds.unique data (response_spec ord data.bg hc w (a+b))
      ((response_spec ord data.bg hc w a).add (response_spec ord data.bg hc w b))]
    exact extract_add c (response_reads ord data.bg hc w a) (response_reads ord data.bg hc w b)
  map_smul' s a := by
    rw [Responds.unique data (response_spec ord data.bg hc w (s • a))
      ((response_spec ord data.bg hc w a).smul s)]
    exact extract_smul c s (response_reads ord data.bg hc w a)

def symbolP (hc : 0 < c) : Step J Directions (Symbols M c) :=
  fun w => (ordinary ord data hc w).toAddMonoidHom

theorem symbolP_stable (hc : 0 < c) :
    StableStep (diskJets M c) (symbolP (J := J) ord data hc) := by
  intro l s f hf
  have h₁ : Size (diskJets M c) l 0 (fun w => w.N^s • f w) := by
    apply hf.scale
    intro w
    have := w.pos
    rw [abs_of_pos (pow_pos w.pos _),RealWindow.weight,RealWindow.weight,pow_zero,div_one]
    exact le_of_eq (by field_simp)
  have h₂ : Size (diskJets M c) l 0 (fun w => ordinary ord data hc w (w.N^s • f w)) :=
    (response_order ord data.bg hc data h₁).extraction c
  have h₃ : Size (diskJets M c) l s
      (fun w => (w.N^s)⁻¹ • ordinary ord data hc w (w.N^s • f w)) := by
    apply h₂.scale
    intro w
    rw [abs_of_pos (inv_pos.mpr (pow_pos w.pos _)),RealWindow.weight,RealWindow.weight,pow_zero,div_one,
      div_eq_mul_inv,mul_comm]
  refine h₃.congr ⟨0,?_⟩
  intro w _
  rw [map_smul,inv_smul_smul₀ (pow_pos w.pos _).ne']
  rfl

theorem physical_vertical (bg : M.Background) (hc : 0 < c)
    {q : Bool → Slice ℂ} (U : LocalClass M J) (f : Window J → Symbols M c) (v : Window J → X) :
    Rapid (dyError (physicalPatch A q data U) (diskChart M c) (quantize bg hc) (symbolDy M c) f v) := by
  intro s
  refine ⟨0,le_rfl,0,?_⟩
  intro w _
  change ‖derivOp w.k⁻¹ Complex.I (quantize bg hc w (f w) (v w)) -
    quantize bg hc w (etaOp (diskChart M c) (f w)) (v w) -
    w.k⁻¹ • quantize bg hc w (symbolDy M c w (f w)) (v w)‖ ≤ _
  rw [left_derivative hc bg,add_sub_cancel_left,sub_self,norm_zero,zero_mul]

theorem physical_commutator (o : Optics F A lee B) (d : Margin h δ)
    (laws : LeftSymbols A)
    {f : Window J → Symbols (medium h) (Real.sqrt δ)}
    (hf : Size (diskJets (medium h) (Real.sqrt δ)) l 0 f)
    (hv : Prepared h δ A m v) (hd : Domain (medium h) m v) :
    Rapid (commError (diskChannel (medium h) F A (select δ) (physicalP (medium h)))
      (quantize (disk_margin h).1 (Real.sqrt_pos.mpr d.pos))
      (symbolP ord (data_of_optics o h) (Real.sqrt_pos.mpr d.pos)) f v) := by
  let data := data_of_optics o h
  let hc := Real.sqrt_pos.mpr d.pos
  have hT := response_order ord data.bg hc data hf
  have hr := reconstructed d laws hT hv
  apply hr.neg.dominated
  intro w
  let Q := quantize data.bg hc w
  let D := response ord data.bg hc w (f w)
  let a := extract (medium h) (Real.sqrt δ) w D
  change ‖action (medium h) w.k⁻¹ (Q (f w) (v w)) -
    Q (f w) (action (medium h) w.k⁻¹ (v w)) - w.k⁻¹ • Q a (v w)‖ ≤
    ‖-(Q a (v w) - D (v w))‖
  rw [(response_spec ord data.bg hc w (f w)).2 _ _ (hd.graph w),← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w.kpos),neg_sub]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (window_k w))

#print axioms symbolP_stable
#print axioms physical_vertical
#print axioms physical_commutator
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
