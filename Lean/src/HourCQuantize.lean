import HourCIntegrate

/-!
Kohn–Nirenberg quantization on the disk. Both cutoffs have now
been fixed. The output is a smooth compact function, even on a
general L² input. We prove separately both linearity in the input
and real linearity in the chart.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.RealWindow.Symbol
open RigidStrip (posCap)

def spatialMask : C(ℂ,ℝ) := ⟨posCap,posCap.continuous⟩

def sampled (s : ℝ) (x : X) (ζ : ℂ) :=
  (((2*π*s)^2:ℝ):ℂ)⁻¹ * Cone.sample spatialMask s ζ x

theorem sample_cont (s : ℝ) (x : X) : Continuous (sampled s x) := by
  have hp : Continuous (probe spatialMask s) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℂ × Disk => (spatialMask (coordinates p.2):ℂ) *
      Complex.exp (((inner ℝ (coordinates p.2) p.1 / s:ℝ):ℂ)*Complex.I))
    fun_prop
  exact continuous_const.mul (((embed area).continuous.comp hp).inner continuous_const)

theorem sample_add (s : ℝ) (x y : X) (ζ : ℂ) :
    sampled s (x+y) ζ = sampled s x ζ + sampled s y ζ := by
  simp only [sampled,Cone.sample,inner_add_right,mul_add]

theorem sample_smul (s : ℝ) (x : X) (b : ℝ) (ζ : ℂ) :
    sampled s (b • x) ζ = (b:ℂ)*sampled s x ζ := by
  simp only [sampled,Cone.sample,inner_smul_right_eq_smul,Complex.real_smul]
  ring

variable {M : Model ℂ} {c : ℝ} (bg : M.Background) (hc : 0 < c)

abbrev Symbols (M : Model ℂ) (c : ℝ) := localRows (tsupport M.χ) c 3
abbrev diskJets (M : Model ℂ) (c : ℝ) := localJets (tsupport M.χ) c 3
abbrev diskChart (M : Model ℂ) (c : ℝ) := localChart (tsupport M.χ) c 3

def integralField (s : ℝ) (u : Symbols M c) (x : X) :=
  superpose (amplitude hc s u) (sampled s x)

theorem integral_smooth (s : ℝ) (u : Symbols M c) (x : X) :
    ContDiff ℝ ∞ (integralField hc s u x) :=
  superpose_smooth (amplitude_smooth hc s u) (sample_cont s x)

theorem integral_support (s : ℝ) (u : Symbols M c) (x : X)
    {z : ℂ} (hz : z ∉ tsupport M.χ) : integralField hc s u x z = 0 := by
  unfold integralField superpose
  simp only [amplitude,value_support u hz,mul_zero,smul_zero,integral_zero]

def asTest (s : ℝ) (u : Symbols M c) (x : X) : CompactTest :=
  ⟨⟨_,(integral_smooth hc s u x).continuous⟩,integral_smooth hc s u x,by
    intro z hz
    exact integral_support hc s u x (fun h => by linarith [(bg.inside z h).1])⟩

theorem integrable_row (s : ℝ) (u : Symbols M c) (x : X) (z : ℂ) :
    IntegrableOn (fun ζ => sampled s x ζ * amplitude hc s u (z,ζ)) momentumDisk :=
  Super_integrable (amplitude_smooth hc s u) (sample_cont s x) z

theorem test_add (s : ℝ) (u : Symbols M c) (x y : X) :
    asTest bg hc s u (x+y) = sumTest (asTest bg hc s u x) (asTest bg hc s u y) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  change integralField hc s u (x+y) z = integralField hc s u x z + integralField hc s u y z
  simp only [integralField,superpose,smul_eq_mul,sample_add,add_mul]
  exact integral_add (integrable_row hc s u x z) (integrable_row hc s u y z)

theorem test_smul (s : ℝ) (u : Symbols M c) (b : ℝ) (x : X) :
    asTest bg hc s u (b • x) = scaleTest (b:ℂ) (asTest bg hc s u x) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  change integralField hc s u (b • x) z = (b:ℂ) * integralField hc s u x z
  simp only [integralField,superpose,smul_eq_mul,sample_smul,mul_assoc,integral_const_mul]

def leftOp (s : ℝ) (u : Symbols M c) : P1Off.Op X where
  toFun x := insertTest (asTest bg hc s u x)
  map_add' x y := by rw [test_add,insert_sum]
  map_smul' b x := by
    rw [test_smul,insert_scale,Complex.coe_smul]
    rfl

theorem amplitude_add (s : ℝ) (u v : Symbols M c) (z ζ : ℂ) :
    amplitude hc s (u+v) (z,ζ) = amplitude hc s u (z,ζ) + amplitude hc s v (z,ζ) := by
  simp only [amplitude,value_add,mul_add]

theorem amplitude_smul (s : ℝ) (u : Symbols M c) (b : ℝ) (z ζ : ℂ) :
    amplitude hc s (b • u) (z,ζ) = (b:ℂ) * amplitude hc s u (z,ζ) := by
  simp only [amplitude,value_smul,Complex.real_smul]
  ring

theorem symbol_add (s : ℝ) (u v : Symbols M c) (x : X) :
    asTest bg hc s (u+v) x = sumTest (asTest bg hc s u x) (asTest bg hc s v x) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  change integralField hc s (u+v) x z = integralField hc s u x z + integralField hc s v x z
  simp only [integralField,superpose,smul_eq_mul,amplitude_add,mul_add]
  exact integral_add (integrable_row hc s u x z) (integrable_row hc s v x z)

theorem symbol_smul (s : ℝ) (u : Symbols M c) (b : ℝ) (x : X) :
    asTest bg hc s (b • u) x = scaleTest (b:ℂ) (asTest bg hc s u x) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  change integralField hc s (b • u) x z = (b:ℂ) * integralField hc s u x z
  simp only [integralField,superpose,smul_eq_mul,amplitude_smul]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ζ => mul_left_comm _ _ _)

variable {J : ℕ}

def quantize : Quantization J Directions X (Symbols M c) := fun w => {
  toFun := leftOp bg hc w.k⁻¹
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro x
    change insertTest (asTest bg hc w.k⁻¹ (u+v) x) = _
    rw [symbol_add,insert_sum]
    rfl
  map_smul' := by
    intro b u
    apply LinearMap.ext
    intro x
    change insertTest (asTest bg hc w.k⁻¹ (b • u) x) = _
    rw [symbol_smul,insert_scale,Complex.coe_smul]
    rfl }

theorem quantized_range (w : Window J) (u : Symbols M c) (x : X) :
    quantize bg hc w u x ∈ tests := ⟨asTest bg hc w.k⁻¹ u x,rfl⟩

theorem quantized_source (w : Window J) (u : Symbols M c) (x : X) :
    sourceCut (quantize bg hc w u x) = quantize bg hc w u x := by
  change pointwise area (shading coordinates)
    (embed area ((asTest bg hc w.k⁻¹ u x).val.comp coordinates)) = _
  rw [pointwise_embed]
  change embed area _ = embed area ((asTest bg hc w.k⁻¹ u x).val.comp coordinates)
  congr 1
  apply ContinuousMap.ext
  intro z
  change shading coordinates z * integralField hc w.k⁻¹ u x (coordinates z) =
    integralField hc w.k⁻¹ u x (coordinates z)
  by_cases hz : coordinates z ∈ tsupport M.χ
  · rw [shade_value coordinates (bg.inside _ hz).1,one_mul]
  rw [integral_support hc _ _ _ hz,mul_zero]

#print axioms integral_smooth
#print axioms quantized_range
#print axioms quantized_source
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
