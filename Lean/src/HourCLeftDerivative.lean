import HourCQuantize

/-!
The first left-symbol rule for this disk quantization is exact:
hD_y of the output equals the quantization of ηu plus h times the
quantization of −i∂_y u. The proof differentiates along z+t i and
uses the mixed row relation defining the symbol.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open RigidStrip (diff)

variable {M : Model ℂ} {c s : ℝ} {J : ℕ}

def symbolDy (M : Model ℂ) (c : ℝ) : Step J Directions (Symbols M c) :=
  spatialLocal (tsupport M.χ) c 3 1

theorem symbolDy_stable (M : Model ℂ) (c : ℝ) :
    StableStep (diskJets M c) (symbolDy (J := J) M c) :=
  local_stable (tsupport M.χ) c 3 1

theorem vertical_line (z : ℂ) (ξ t : ℝ) :
    baseAt (z+t • Complex.I) ξ = line (baseAt z ξ) 1 t := by
  funext i
  fin_cases i <;> simp [baseAt,line,Complex.real_smul]

theorem eta_value (u : Symbols M c) (z ζ : ℂ) (he : ζ.im ∈ zone c 3) :
    RealWindow.Symbol.value (etaOp (diskChart M c) u) z ζ = (ζ.im:ℂ)*RealWindow.Symbol.value u z ζ := by
  let i : Site c 3 := ⟨[],baseAt z ζ.re,ζ.im,he⟩
  have h := OffAxis.action_matches (diskChart M c) _ contDiffOn_id u i rfl
  change (jets c 3).value i 0 (etaOp (diskChart M c) u).val =
    (ζ.im:ℂ) * (jets c 3).value i 0 u.val at h
  rw [eval_zero,eval_zero] at h
  exact h

theorem value_line (w : Window J) (u : Symbols M c) (z ζ : ℂ) (he : ζ.im ∈ zone c 3) :
    HasDerivAt (fun t : ℝ => RealWindow.Symbol.value u (z+t • Complex.I) ζ)
      (Complex.I * RealWindow.Symbol.value (symbolDy M c w u) z ζ) 0 := by
  have hv : Complex.I * RealWindow.Symbol.value (symbolDy M c w u) z ζ =
      u.val.val [1] (baseAt z ζ.re) ζ.im := by
    change Complex.I * (-Complex.I * u.val.val [1] (baseAt z ζ.re) ζ.im) = _
    rw [← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  rw [hv]
  simp only [RealWindow.Symbol.value,vertical_line]
  exact u.val.property.2.2 1 [] _ _ he

theorem carrier_line (s : ℝ) (z ζ : ℂ) :
    HasDerivAt (fun t : ℝ => carrier s (z+t • Complex.I) ζ)
      (carrier s z ζ * (((ζ.im / s : ℝ):ℂ)*Complex.I)) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => inner ℝ (z+t • Complex.I) ζ) ζ.im 0 := by
    simp only [inner_add_left,real_inner_smul_left,Model.vertical]
    simpa only [one_mul] using!
      (((hasDerivAt_id' (0:ℝ)).mul_const ζ.im).const_add (inner ℝ z ζ))
  simpa only [carrier,zero_smul,add_zero] using!
    (((h₁.div_const s).ofReal_comp.mul_const Complex.I).cexp)

variable (hc : 0 < c)

theorem amplitude_dy (w : Window J) (u : Symbols M c) (z ζ : ℂ) :
    let h := w.k⁻¹;
    -Complex.I*(h:ℂ) * fderiv ℝ (fun y => amplitude hc h u (y,ζ)) z Complex.I =
      amplitude hc h (etaOp (diskChart M c) u) (z,ζ) +
      (h:ℂ)*amplitude hc h (symbolDy M c w u) (z,ζ) := by
  intro h
  have hg := amplitude_smooth hc h u
  have hline : HasDerivAt (fun t : ℝ => z+t • Complex.I) Complex.I 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const Complex.I).const_add z
  have hs : HasDerivAt (fun t : ℝ => amplitude hc h u (z+t • Complex.I,ζ))
      (fderiv ℝ (fun y => amplitude hc h u (y,ζ)) z Complex.I) 0 := by
    have hh : DifferentiableAt ℝ (fun y => amplitude hc h u (y,ζ)) (z+(0:ℝ) • Complex.I) :=
      (first_derivative hg _ _).differentiableAt
    simpa only [Function.comp_def,zero_smul,add_zero] using hh.hasFDerivAt.comp_hasDerivAt
      (0:ℝ) hline
  by_cases he : ζ.im ∈ zone c 3
  · have hh := ((carrier_line h z ζ).const_mul (gate hc ζ:ℂ)).mul (value_line w u z ζ he)
    rw [hs.unique hh,amplitude,amplitude,eta_value _ _ _ he]
    simp only [zero_smul,add_zero,Complex.ofReal_div]
    have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr w.kpos).ne'
    field_simp
    <;> ring_nf
    <;> simp only [Complex.I_sq]
    <;> ring
  have hz := (gate_dead hc he).self_of_nhds
  have hd : fderiv ℝ (fun y => amplitude hc h u (y,ζ)) z Complex.I = 0 := by
    apply hs.unique
    simp only [amplitude,hz,Complex.ofReal_zero,zero_mul]
    exact hasDerivAt_const _ _
  rw [hd]
  simp only [amplitude,hz,Complex.ofReal_zero,zero_mul,mul_zero,add_zero]

theorem field_dy (w : Window J) (u : Symbols M c) (x : X) (z : ℂ) :
    let h := w.k⁻¹;
    -Complex.I*(h:ℂ) * diff Complex.I (integralField hc h u x) z =
      integralField hc h (etaOp (diskChart M c) u) x z +
      (h:ℂ)*integralField hc h (symbolDy M c w u) x z := by
  intro h
  let m := sampled h x
  let a := etaOp (diskChart M c) u
  let b := symbolDy M c w u
  change -Complex.I*(h:ℂ)*fderiv ℝ (superpose (amplitude hc h u) m) z Complex.I =
    superpose (amplitude hc h a) m z + (h:ℂ)*superpose (amplitude hc h b) m z
  rw [superpose_diff (amplitude_smooth hc h u) (sample_cont h x)]
  simp only [superpose,smul_eq_mul]
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (integrable_row hc h a x z) ((integrable_row hc h b x z).const_mul (h:ℂ))]
  apply integral_congr_ae
  refine ae_of_all _ (fun ζ => ?_)
  dsimp only
  rw [mul_left_comm _ (m ζ),amplitude_dy hc w u z ζ]
  unfold a b
  ring

theorem left_derivative (bg : M.Background) (w : Window J) (u : Symbols M c) (x : X) :
    derivOp w.k⁻¹ Complex.I (quantize bg hc w u x) =
      quantize bg hc w (etaOp (diskChart M c) u) x +
      w.k⁻¹ • quantize bg hc w (symbolDy M c w u) x := by
  change derivOp w.k⁻¹ Complex.I (insertTest (asTest bg hc w.k⁻¹ u x)) =
    insertTest (asTest bg hc w.k⁻¹ (etaOp _ u) x) +
      w.k⁻¹ • insertTest (asTest bg hc w.k⁻¹ (symbolDy M c w u) x)
  have hscale (b : ℝ) (v : X) : (b:ℂ) • v = b • v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (b:ℂ) v, Lp.coeFn_smul b v] with z hc hr
    rw [hc,hr,Pi.smul_apply,Pi.smul_apply,Complex.coe_smul]
  rw [deriv_op,← hscale w.k⁻¹,← insert_scale,← insert_sum]
  congr 1
  apply Subtype.ext
  apply ContinuousMap.ext
  exact field_dy hc w u x

#print axioms value_line
#print axioms amplitude_dy
#print axioms left_derivative
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
