import FinishAGarding
import FinishAContractions
import Helmholtz.P1S4DTruncate
import Helmholtz.P1S4Model

/-! Weak quantizer identities. Compact physical tests suffice for
the graph, so the auxiliary noncompact symbols do not require a
pointwise Fourier integral on all of L². -/
noncomputable section
open Set MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Mode
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff SchwartzMap Real InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {ε c C : ℝ} {U V : Op} {a b : Symbol}
   {φ ψ : Plane → ℂ}

/-- Standard left Fourier quantization on Schwartz probes. The phase
and the dilation are fixed as in FourierActs. -/
def probe (u v : 𝓢(Plane,ℂ)) (y : Pair) :=
  star (u y.1) * mode y.1 y.2 * (𝓕 v) y.2

def probePoint (ε : ℝ) (y : Pair) : Pair := (y.1,(2*π*ε) • y.2)

def probeOp (u v : 𝓢(Plane,ℂ)) (T : Op) :=
  inner ℂ (u.toLp 2 volume : State) (T (v.toLp 2 volume))

theorem probe_continuous (u v : 𝓢(Plane,ℂ)) : Continuous (probe u v) :=
  ((u.continuous.comp continuous_fst).star.mul mode_continuous).mul
    ((𝓕 v).continuous.comp continuous_snd)

theorem probe_integrable (u v : 𝓢(Plane,ℂ)) : Integrable (probe u v) := by
  have hi : Integrable (fun z : Pair => ‖u z.1‖ * ‖(𝓕 v) z.2‖)
      ((volume : Measure Plane).prod volume) :=
    u.integrable.norm.mul_prod (𝓕 v).integrable.norm
  refine hi.mono' (probe_continuous u v).aestronglyMeasurable ?_
  filter_upwards with y
  simp [probe,norm_mul,mode_norm]

def Reads (ε : ℝ) (a : Symbol) (U : Op) :=
  ContDiff ℝ ∞ a ∧ (∃ A : ℝ, ∀ y, ‖a y‖ ≤ A) ∧
    ∀ u v : 𝓢(Plane,ℂ),
      probeOp u v U = ∫ y : Pair, probe u v y * a (probePoint ε y)

theorem Reads.integrable (h : Reads ε a U) (u v : 𝓢(Plane,ℂ)) :
    Integrable (fun y : Pair => probe u v y * a (probePoint ε y)) := by
  obtain ⟨A,hA⟩ := h.2.1
  have hp : Continuous (probePoint ε) := by unfold probePoint; fun_prop
  refine ((probe_integrable u v).norm.mul_const A).mono'
    ((probe_continuous u v).mul (h.1.continuous.comp hp)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)

theorem Reads.add (h : Reads ε a U) (k : Reads ε b V) :
    Reads ε (a+b) (U+V) := by
  obtain ⟨A,hA⟩ := h.2.1
  obtain ⟨D,hD⟩ := k.2.1
  refine ⟨h.1.add k.1,⟨A+D,fun y => (norm_add_le _ _).trans (add_le_add (hA y) (hD y))⟩,?_⟩
  intro u v
  change inner ℂ _ (U _ + V _) = _
  rw [inner_add_right]
  change probeOp u v U + probeOp u v V = _
  rw [h.2.2 u v,k.2.2 u v,← integral_add (h.integrable u v) (k.integrable u v)]
  simp only [Pi.add_apply,mul_add]

theorem Reads.smul (h : Reads ε a U) (s : ℂ) :
    Reads ε (s • a) (s • U) := by
  obtain ⟨A,hA⟩ := h.2.1
  refine ⟨h.1.const_smul s,⟨‖s‖*A,?_⟩,?_⟩
  · intro y
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)
  intro u v
  change inner ℂ _ (s • U _) = _
  rw [inner_smul_right]
  change s * probeOp u v U = _
  rw [h.2.2 u v,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem Reads.real (h : Reads ε a U) (s : ℝ) : Reads ε (s • a) (s • U) := by
  simpa only [Complex.coe_smul] using h.smul (s:ℂ)

theorem Reads.sub (h : Reads ε a U) (k : Reads ε b V) :
    Reads ε (a-b) (U-V) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

def density (ε : ℝ) (φ : Plane → ℂ) (v : 𝓢(Plane,ℂ)) (a : Symbol) (y : Pair) :=
  φ y.1 * mode y.1 y.2 * (𝓕 v) y.2 * a (probePoint ε y)

theorem Reads.test (h : Reads ε a U) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (v : 𝓢(Plane,ℂ)) :
    Integrable (density ε φ v a) ((volume : Measure Plane).prod volume) ∧
    (∫ y : Plane, φ y * U (v.toLp 2 volume) y) =
      ∫ ξ : Plane, ∫ y : Plane, density ε φ v a (y,ξ) := by
  have hc : HasCompactSupport (fun y => star (φ y)) := hk.comp_left (star_zero ℂ)
  let t : 𝓢(Plane,ℂ) := hc.toSchwartzMap (Complex.conjCLE.contDiff.comp hφ)
  have hs (y : Plane) : star (t y) = φ y := star_star _
  have ht : (fun y : Pair => probe t v y * a (probePoint ε y)) = density ε φ v a := by
    funext y
    rw [probe,density,hs]
  have hi := h.integrable t v
  rw [ht] at hi
  refine ⟨hi,?_⟩
  have he := h.2.2 t v
  rw [ht] at he
  refine Eq.trans ?_ (he.trans (integral_prod_symm _ hi))
  rw [probeOp,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [t.coeFn_toLp 2 volume] with y hy
  rw [hy,RCLike.inner_apply,mul_comm,← hs y]
  <;> rfl

def along (i : Fin 2) (φ : Plane → ℂ) (y : Plane) := fderiv ℝ φ y (axis i)
def minusLap (ε : ℝ) (φ : Plane → ℂ) (y : Plane) :=
  -(ε:ℂ)^2 * (along 0 (along 0 φ) y + along 1 (along 1 φ) y)

theorem along_smooth (h : ContDiff ℝ ∞ φ) (i : Fin 2) : ContDiff ℝ ∞ (along i φ) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem along_compact (h : HasCompactSupport φ) (i : Fin 2) :
    HasCompactSupport (along i φ) := h.fderiv_apply ℝ _

theorem minusLap_smooth (h : ContDiff ℝ ∞ φ) (ε : ℝ) : ContDiff ℝ ∞ (minusLap ε φ) :=
  contDiff_const.mul ((along_smooth (along_smooth h 0) 0).add
    (along_smooth (along_smooth h 1) 1))

theorem minusLap_compact (h : HasCompactSupport φ) (ε : ℝ) :
    HasCompactSupport (minusLap ε φ) :=
  ((along_compact (along_compact h 0) 0).add (along_compact (along_compact h 1) 1)).mul_left

theorem test_parts (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin 2) :
    (∫ y, along i φ y * ψ y) = -(∫ y, φ y * along i ψ y) := by
  have hi : Integrable (fun y => along i φ y * ψ y) :=
    ((along_smooth hφ i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
    (along_compact hk i).mul_right
  have hj : Integrable (fun y => φ y * along i ψ y) :=
    (hφ.continuous.mul (along_smooth hψ i).continuous).integrable_of_hasCompactSupport
    hk.mul_right
  have hl : Integrable (fun y => φ y * ψ y) :=
    (hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hk.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f:=φ) (g:=ψ) (v:=axis i)
    hi hj hl
    (fun y _ => hφ.differentiable (by simp) y) (fun y _ => hψ.differentiable (by simp) y)
  rw [show (∫ y, φ y * along i ψ y) = -(∫ y, along i φ y * ψ y) from h,neg_neg]

theorem test_twice (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin 2) :
    (∫ y, along i (along i φ) y * ψ y) = ∫ y, φ y * along i (along i ψ) y := by
  rw [test_parts (along_smooth hφ i) (along_compact hk i) hψ,
    test_parts hφ hk (along_smooth hψ i),neg_neg]

theorem test_laplacian (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (ε : ℝ) :
    (∫ y, minusLap ε φ y * ψ y) = ∫ y, φ y * minusLap ε ψ y := by
  have hi (i : Fin 2) : Integrable (fun y => along i (along i φ) y * ψ y) :=
    ((along_smooth (along_smooth hφ i) i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
      (along_compact (along_compact hk i) i).mul_right
  have hj (i : Fin 2) : Integrable (fun y => φ y * along i (along i ψ) y) :=
    (hφ.continuous.mul (along_smooth (along_smooth hψ i) i).continuous).integrable_of_hasCompactSupport
      hk.mul_right
  simp only [minusLap,mul_assoc,mul_left_comm (φ _) (-(ε:ℂ)^2),integral_const_mul]
  congr 1
  simp only [add_mul,mul_add]
  rw [integral_add (hi 0) (hi 1),integral_add (hj 0) (hj 1),
    test_twice hφ hk hψ 0,test_twice hφ hk hψ 1]

/-- The distributional characterization of the Fourier Laplacian on
L². This statement is independent of weights or quantizers. -/
def WeakLaplace :=
  ∀ ε : ℝ, 0 < ε → ∀ U V : State,
    (∀ φ : Plane → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, minusLap ε φ y * U y) = ∫ y, φ y * V y) →
    Laplacian ε U V

def field (ε : ℝ) (a : Symbol) (ξ y : Plane) :=
  mode y ξ * a (probePoint ε (y,ξ))

theorem mode_smooth_local (ξ : Plane) :
    ContDiff ℝ ∞ (fun y : Plane => mode y ξ) := by
  have h : ContDiff ℝ ∞ (fun y : Plane => inner ℝ y ξ) := contDiff_id.inner ℝ contDiff_const
  have ht : ContDiff ℝ ∞ (fun y : Plane => 2*π*inner ℝ y ξ) := contDiff_const.mul h
  have hc : ContDiff ℝ ∞ (fun y : Plane => ((2*π*inner ℝ y ξ:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ht
  simp only [mode_eq]
  exact (hc.mul (contDiff_const (c:=Complex.I))).cexp

theorem field_smooth (ha : ContDiff ℝ ∞ a) (ε : ℝ) (ξ : Plane) :
    ContDiff ℝ ∞ (field ε a ξ) := by
  have hz : ContDiff ℝ ∞ (fun y : Plane => (y,(2*π*ε) • ξ)) :=
    contDiff_id.prodMk (contDiff_const (c:=(2*π*ε) • ξ))
  exact (mode_smooth_local ξ).mul (ha.comp hz)

def mass (m : Plane → ℝ) (y : Plane) := (Real.sqrt (m y):ℂ)
def mu (m : Plane → ℝ) (y : Plane) := (mass m y)⁻¹

variable {m : Plane → ℝ}
theorem mass_ne (hm : ∀ y, 0 < m y) (y : Plane) : mass m y ≠ 0 := by
  unfold mass
  exact_mod_cast (Real.sqrt_pos.mpr (hm y)).ne'

theorem mass_smooth (hm : ContDiff ℝ ∞ m) (hp : ∀ y, 0 < m y) :
    ContDiff ℝ ∞ (mass m) :=
  Complex.ofRealCLM.contDiff.comp (hm.sqrt fun y => (hp y).ne')

theorem mu_smooth (hm : ContDiff ℝ ∞ m) (hp : ∀ y, 0 < m y) :
    ContDiff ℝ ∞ (mu m) :=
  (mass_smooth hm hp).inv (mass_ne hp)

theorem read_pairing (ha : Reads ε a U) (hb : Reads ε b V)
    (hm : ContDiff ℝ ∞ m) (hp : ∀ y, 0 < m y)
    (h : ∀ ξ, minusLap ε (mu m * field ε a ξ) = mass m * field ε b ξ)
    (v : 𝓢(Plane,ℂ)) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ y, (minusLap ε φ y * mu m y) * U (v.toLp 2 volume) y) =
      ∫ y, (φ y * mass m y) * V (v.toLp 2 volume) y := by
  have h₁ := (ha.test ((minusLap_smooth hφ ε).mul (mu_smooth hm hp))
    (minusLap_compact hk ε).mul_right v).2
  have h₂ := (hb.test (hφ.mul (mass_smooth hm hp)) hk.mul_right v).2
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  apply integral_congr_ae
  filter_upwards with ξ
  have he (p r : Plane → ℂ) (s : Symbol) :
      (∫ y : Plane, density ε (fun t => p t * r t) v s (y,ξ)) =
      (∫ y, p y * (r * field ε s ξ) y) * (𝓕 v) ξ := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    simp only [density,Pi.mul_apply,field]
    ring
  rw [he,he,test_laplacian (ψ:=mu m * field ε a ξ) hφ hk
    ((mu_smooth hm hp).mul (field_smooth ha.1 ε ξ)),h]

theorem graph_from_pairing (hL : WeakLaplace) (he : InRange ε)
    (ha : Reads ε a U) (hb : Reads ε b V) (hm : ContDiff ℝ ∞ m)
    (hv : ∀ y, c ≤ m y ∧ m y ≤ C)
    (hc : 0 < c) (hC : 0 < C)
    (h : ∀ ξ, minusLap ε (mu m * field ε a ξ) = mass m * field ε b ξ) :
    ∀ w, Graph m ε (U w) (V w) := by
  have hp (y : Plane) := hc.trans_le (hv y).1
  obtain ⟨L⟩ := exists_model ε hc hC hm.continuous hv
  have hu : Continuous (fun y => (Real.sqrt (m y))⁻¹) :=
    hm.continuous.sqrt.inv₀ (fun y => (Real.sqrt_pos.mpr (hp y)).ne')
  obtain ⟨M,hM,_⟩ := multiplier hu.measurable
    (inv_nonneg.mpr (Real.sqrt_nonneg c)) (fun y => by
      rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hp y)))]
      simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr hc)
        (Real.sqrt_le_sqrt (hv y).1))
  have pair (v : 𝓢(Plane,ℂ)) :
      Graph m ε (U (v.toLp 2 volume)) (V (v.toLp 2 volume)) := by
    let w := v.toLp 2 volume
    refine ⟨M (U w),L.M (V w),?_,L.mass _,?_⟩
    · filter_upwards [hM (U w)] with y hy
      rw [hy,Complex.ofReal_inv]
      exact (mul_inv_cancel_left₀ (mass_ne hp y) _).symm
    apply hL _ he.1
    intro φ hφ hk
    have hid := read_pairing ha hb hm hp h v hφ hk
    refine Eq.trans ?_ (hid.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hM (U w)] with y hy
      change minusLap ε φ y * M (U w) y = _
      rw [hy,Complex.ofReal_inv,← mul_assoc]
      rfl
    apply integral_congr_ae
    filter_upwards [L.mass (V w)] with y hy
    change _ = φ y * L.M (V w) y
    rw [hy,← mul_assoc]
    rfl
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  intro w
  have h' (u : State) : Graph m ε (U u) (V u) ↔ L.J (V u + U u) = U u := by
    rw [← L.graph_iff,add_sub_cancel_right]
  rw [h']
  refine hd.induction_on (p:=fun u => L.J (V u+U u) = U u) w ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  exact fun v => (h' _).mp (pair v)

#print axioms graph_from_pairing
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end


/-! Differentiate the true half-density and the Fourier plane wave
along each axis. All profiles are unscaled here. -/
noncomputable section
open Set MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving Helmholtz.P1S4Mode
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff SchwartzMap Real InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {ε : ℝ} {m : Plane → ℝ} {φ ψ : Plane → ℂ}

theorem along_add (h : ContDiff ℝ ∞ φ) (k : ContDiff ℝ ∞ ψ) (i : Fin 2) :
    along i (φ+ψ) = along i φ + along i ψ := by
  funext y
  unfold along
  rw [fderiv_add (h.differentiable (by simp) y) (k.differentiable (by simp) y)]
  rfl

theorem along_mul (h : ContDiff ℝ ∞ φ) (k : ContDiff ℝ ∞ ψ) (i : Fin 2) :
    along i (φ*ψ) = along i φ * ψ + φ * along i ψ := by
  funext y
  unfold along
  rw [fderiv_mul (h.differentiable (by simp) y) (k.differentiable (by simp) y)]
  simp only [Pi.add_apply,Pi.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,op_smul_eq_mul]
  ring

theorem along_const (s : ℂ) (i : Fin 2) :
    along i (fun _ : Plane => s) = 0 := by
  funext y
  simp [along]

theorem along_scale (h : ContDiff ℝ ∞ φ) (s : ℂ) (i : Fin 2) :
    along i (s • φ) = s • along i φ := by
  change along i ((fun _ : Plane => s)*φ) = _
  rw [along_mul contDiff_const h,along_const,zero_mul,zero_add]
  rfl

theorem along_twice (h : ContDiff ℝ ∞ φ) (k : ContDiff ℝ ∞ ψ) (i : Fin 2) (y : Plane) :
    along i (along i (φ*ψ)) y =
      along i (along i φ) y * ψ y + 2 * along i φ y * along i ψ y +
        φ y * along i (along i ψ) y := by
  rw [along_mul h k,along_add (φ:=along i φ * ψ) (ψ:=φ * along i ψ)
    ((along_smooth h i).mul k) (h.mul (along_smooth k i)),
    along_mul (along_smooth h i) k,along_mul h (along_smooth k i)]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

def medium (m : Plane → ℝ) := Complex.ofRealCLM ∘ m

theorem medium_smooth (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (medium m) :=
  Complex.ofRealCLM.contDiff.comp hm

theorem medium_ne (hp : ∀ y, 0 < m y) (y : Plane) : medium m y ≠ 0 := by
  change (m y:ℂ) ≠ 0
  exact_mod_cast (hp y).ne'

theorem mass_sq (hp : ∀ y, 0 < m y) (y : Plane) :
    mass m y ^ 2 = medium m y := by
  rw [mass,← Complex.ofReal_pow,Real.sq_sqrt (hp y).le]
  rfl

theorem mu_identity (hp : ∀ y, 0 < m y) :
    mu m * mu m * medium m = 1 := by
  funext y
  rw [Pi.mul_apply,Pi.mul_apply,Pi.one_apply,← mass_sq hp,mu]
  have hn := mass_ne hp y
  field_simp

theorem twice_mu (hm : ContDiff ℝ ∞ m) (hp : ∀ y, 0 < m y) (i : Fin 2) :
    ((2:ℂ) • medium m) * along i (mu m) + mu m * along i (medium m) = 0 := by
  have hu := mu_smooth hm hp
  have hs := medium_smooth hm
  have h := congrArg (along i) (mu_identity hp)
  rw [along_mul (φ:=mu m * mu m) (hu.mul hu) hs,along_mul hu hu,
    show along i (1:Plane → ℂ) = 0 from along_const 1 i] at h
  funext y
  apply mul_left_cancel₀ (show mu m y ≠ 0 from inv_ne_zero (mass_ne hp y))
  have ht := congrFun h y
  simp only [Pi.mul_apply,Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at ht ⊢
  linear_combination ht

theorem mu_first (hm : ContDiff ℝ ∞ m) (hp : ∀ y, 0 < m y) (i : Fin 2) (y : Plane) :
    along i (mu m) y = -mu m y * along i (medium m) y / (2*medium m y) := by
  have ht := congrFun (twice_mu hm hp i) y
  simp only [Pi.mul_apply,Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at ht
  apply (eq_div_iff (mul_ne_zero (by norm_num) (medium_ne hp y))).mpr
  linear_combination ht

theorem mu_second (hm : ContDiff ℝ ∞ m) (hp : ∀ y, 0 < m y) (i : Fin 2) (y : Plane) :
    along i (along i (mu m)) y =
      mu m y * (3*along i (medium m) y ^ 2/(4*medium m y ^ 2) -
        along i (along i (medium m)) y/(2*medium m y)) := by
  have hu := mu_smooth hm hp
  have hs := medium_smooth hm
  have hc : ContDiff ℝ ∞ ((2:ℂ) • medium m) := hs.const_smul (2:ℂ)
  have h := congrArg (along i) (twice_mu hm hp i)
  rw [along_add (φ:=((2:ℂ) • medium m) * along i (mu m)) (ψ:=mu m * along i (medium m))
      (hc.mul (along_smooth hu i)) (hu.mul (along_smooth hs i)),
    along_mul hc (along_smooth hu i),along_mul hu (along_smooth hs i),along_scale hs,
    show along i (0:Plane → ℂ) = 0 from along_const 0 i] at h
  have ht := congrFun h y
  simp only [Pi.mul_apply,Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
    mu_first hm hp] at ht
  have hn := medium_ne hp y
  field_simp at ht
  calc
    _ = (mu m y * (3*along i (medium m) y ^ 2 -
          2*medium m y*along i (along i (medium m)) y)) / (4*medium m y ^ 2) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))).mpr
      linear_combination ht
    _ = _ := by field_simp <;> ring

def planeMode (ξ : Plane) (y : Plane) := mode y ξ
def rate (ξ : Plane) (i : Fin 2) : ℂ := ((2*π*ξ i:ℝ):ℂ)*Complex.I

theorem planeMode_smooth (ξ : Plane) : ContDiff ℝ ∞ (planeMode ξ) :=
  mode_smooth_local ξ

theorem planeMode_along (ξ : Plane) (i : Fin 2) :
    along i (planeMode ξ) = rate ξ i • planeMode ξ := by
  funext y
  have hline : HasDerivAt (fun t : ℝ => y+t • axis i) (axis i) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add y
  have h := ((planeMode_smooth ξ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hline
  have he : planeMode ξ ∘ (fun t : ℝ => y+t • axis i) =
      fun t : ℝ => planeMode ξ y * Complex.exp ((t:ℂ)*rate ξ i) := by
    funext t
    simp only [Function.comp_apply,planeMode,mode_eq,rate,inner_add_left,real_inner_smul_left,
      axis,EuclideanSpace.inner_single_left,Real.inner_apply,mul_one,one_mul,← Complex.exp_add,
      Complex.ofReal_add,Complex.ofReal_mul,map_one,Complex.ofReal_one]
    congr 1
    ring
  rw [he] at h
  have h' := (((Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const
    (rate ξ i)).cexp).const_mul (planeMode ξ y)
  have hu := h.unique h'
  simpa [along,Complex.ofRealCLM_apply,mul_comm] using! hu

theorem planeMode_twice (ξ : Plane) (i : Fin 2) (y : Plane) :
    along i (along i (planeMode ξ)) y = rate ξ i ^ 2 * planeMode ξ y := by
  rw [planeMode_along,along_scale (planeMode_smooth ξ),planeMode_along]
  simp [pow_two,mul_assoc]

end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end

noncomputable section
open Set MeasureTheory FourierTransform Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Evolution Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff SchwartzMap Real InnerProduct
open LineDeriv Laplacian
namespace Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {φ ψ : Plane → ℂ} {F G : ℝ → Plane → ℂ} {a b : ℂ}

def converges (F : ℝ → Plane → ℂ) (a : ℂ) :=
  (∀ r, Integrable (F r)) ∧ Tendsto (fun r => ∫ y, F r y) (𝓝 (0:ℝ)) (𝓝 a)

theorem converges.add (h : converges F a) (k : converges G b) :
    converges (fun r y => F r y + G r y) (a+b) := by
  refine ⟨fun r => (h.1 r).add (k.1 r),?_⟩
  simp_rw [integral_add (h.1 _) (k.1 _)]
  exact h.2.add k.2

theorem converges.scalar (h : converges F a) {g : ℝ → ℂ} (hg : Continuous g) :
    converges (fun r y => g r * F r y) (g 0*a) := by
  refine ⟨fun r => (h.1 r).const_mul _,?_⟩
  simp_rw [integral_const_mul]
  exact (hg.tendsto 0).mul h.2

theorem converges.congr (h : converges F a) (he : ∀ r y, G r y = F r y) (ha : b = a) :
    converges G b := by rw [funext (fun r => funext (he r)),ha]; exact h

theorem converges.dilation (h : Continuous ψ) (hk : HasCompactSupport ψ)
    (hi : Integrable φ) :
    converges (fun r : ℝ => fun y => ψ (r • y) * φ y) (ψ 0 * ∫ y, φ y) := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuous h
  have h₀ (r : ℝ) : AEStronglyMeasurable (fun y => ψ (r • y) * φ y) volume :=
    (h.comp ((continuous_const (y:=r)).smul (continuous_id : Continuous (id : Plane → Plane)))).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  have h₁ (r : ℝ) : ∀ᵐ y ∂volume, ‖ψ (r • y) * φ y‖ ≤ A * ‖φ y‖ := by
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
  have hb := hi.norm.const_mul A
  refine ⟨fun r => hb.mono' (h₀ r) (h₁ r),?_⟩
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall h₀)
    (Eventually.of_forall h₁) hb ?_
  filter_upwards with y
  have ht : Continuous (fun r : ℝ => ψ (r • y)) :=
    h.comp ((continuous_id : Continuous (id : ℝ → ℝ)).smul (continuous_const (y:=y)))
  simpa using! ((ht.tendsto 0).mul (tendsto_const_nhds (x:=φ y)))

def shrink (r : ℝ) (ψ : Plane → ℂ) (y : Plane) := ψ (r • y)
theorem shrink_smooth (h : ContDiff ℝ ∞ ψ) (r : ℝ) : ContDiff ℝ ∞ (shrink r ψ) :=
  h.comp ((contDiff_const (c:=r)).smul (contDiff_id : ContDiff ℝ ∞ (id : Plane → Plane)))

theorem shrink_along (h : ContDiff ℝ ∞ ψ) (i : Fin 2) (r : ℝ) :
    along i (shrink r ψ) = (r:ℂ) • shrink r (along i ψ) := by
  funext y
  have hu := ((h.differentiable (by simp) (r • y)).hasFDerivAt.comp y
    (hasFDerivAt_id y |>.const_smul r))
  change fderiv ℝ (ψ ∘ (fun u : Plane => r • u)) y (axis i) = _
  rw [hu.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,map_smul]
  simp only [Pi.smul_apply,shrink,along,Complex.coe_smul]

theorem shrink_twice (h : ContDiff ℝ ∞ ψ) (i : Fin 2) (r : ℝ) :
    along i (along i (shrink r ψ)) = (r:ℂ)^2 • shrink r (along i (along i ψ)) := by
  rw [shrink_along h,along_scale (shrink_smooth (along_smooth h i) r),
    shrink_along (along_smooth h i),smul_smul,pow_two]

theorem test_product (φ : 𝓢(Plane,ℂ)) (u : State) :
    Integrable (fun y => φ y * u y) :=
  (φ.memLp 2 volume).integrable_mul (Lp.memLp u)

theorem second_cut (h : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (h₀ : ψ 0 = 1)
    (φ : 𝓢(Plane,ℂ)) (u : State) (i : Fin 2) :
    converges (fun r y => along i (along i (shrink r ψ * (φ : Plane → ℂ))) y * u y)
      (∫ y, along i (along i φ) y * u y) := by
  have h₁ := converges.dilation (along_smooth (along_smooth h i) i).continuous
    (along_compact (along_compact hk i) i) (test_product φ u)
  have h₂ := converges.dilation (along_smooth h i).continuous (along_compact hk i)
    (test_product (∂_{axis i} φ) u)
  have h₃ := converges.dilation h.continuous hk (test_product (∂_{axis i} (∂_{axis i} φ)) u)
  have ha : Continuous (fun r : ℝ => (r:ℂ)^2) := by fun_prop
  have hb : Continuous (fun r : ℝ => 2*(r:ℂ)) := by fun_prop
  refine (((h₁.scalar ha).add (h₂.scalar hb)).add h₃).congr ?_ ?_
  · intro r y
    rw [along_twice (ψ:=(φ : Plane → ℂ)) (shrink_smooth h r) φ.smooth',
      shrink_twice h,shrink_along h]
    simp only [Pi.smul_apply,smul_eq_mul,shrink]
    change _ = (r:ℂ)^2*(along i (along i ψ) (r • y) * (φ y * u y)) +
      2*(r:ℂ) * (along i ψ (r • y) * (along i φ y * u y)) +
      ψ (r • y) * (along i (along i φ) y * u y)
    ring
  simp [h₀] <;> rfl

theorem laplace_cut (h : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (h₀ : ψ 0 = 1)
    (φ : 𝓢(Plane,ℂ)) (u : State) (ε : ℝ) :
    converges (fun r y => minusLap ε (shrink r ψ * (φ : Plane → ℂ)) y * u y)
      (∫ y, minusLap ε φ y * u y) := by
  have ha := (second_cut h hk h₀ φ u 0).add (second_cut h hk h₀ φ u 1)
  refine (ha.scalar (continuous_const (y:=-(ε:ℂ)^2))).congr ?_ ?_
  · intro r y
    simp only [minusLap]
    ring
  have h₁ := test_product (∂_{axis 0} (∂_{axis 0} φ)) u
  have h₂ := test_product (∂_{axis 1} (∂_{axis 1} φ)) u
  simp only [minusLap,mul_assoc,integral_const_mul]
  congr 1
  simp only [add_mul]
  exact integral_add h₁ h₂

theorem schwartz_test (ε : ℝ) (u v : State)
    (h : ∀ φ : Plane → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, minusLap ε φ y * u y) = ∫ y, φ y * v y)
    (φ : 𝓢(Plane,ℂ)) : (∫ y, minusLap ε φ y * u y) = ∫ y, φ y * v y := by
  let b : ContDiffBump (0:Plane) := ⟨1,2,one_pos,by norm_num⟩
  let ψ : Plane → ℂ := Complex.ofRealCLM ∘ b
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hk : HasCompactSupport ψ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have h₀ : ψ 0 = 1 := by
    change (b 0 : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by simp [b]))]
    simp
  have hl := (laplace_cut hψ hk h₀ φ u ε).2
  have hr := (converges.dilation hψ.continuous hk (test_product φ v)).2
  rw [h₀,one_mul] at hr
  refine tendsto_nhds_unique_of_eventuallyEq
    (hl.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))) (hr.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  have ht := h _ ((shrink_smooth hψ r).mul φ.smooth') (hk.comp_smul hp.ne').mul_right
  refine ht.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_assoc] <;> rfl

theorem laplace_test_eq (ε : ℝ) (φ : 𝓢(Plane,ℂ)) (y : Plane) :
    minusLap ε φ y = -(ε:ℂ)^2 * (Δ φ) y := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ) φ,Fin.sum_univ_two]
  simp only [SchwartzMap.add_apply,EuclideanSpace.basisFun_apply,minusLap,axis]
  <;> rfl

theorem distributional_laplace (ε : ℝ) (u v : State)
    (h : ∀ φ : Plane → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, minusLap ε φ y * u y) = ∫ y, φ y * v y) :
    -(ε:ℂ)^2 • Δ (u : 𝓢'(Plane,ℂ)) = (v : 𝓢'(Plane,ℂ)) := by
  ext φ
  have ht := schwartz_test ε u v h φ
  simp only [laplace_test_eq,mul_assoc,integral_const_mul] at ht
  change -(ε:ℂ)^2 * (Δ (u : 𝓢'(Plane,ℂ))) φ = (v : 𝓢'(Plane,ℂ)) φ
  simpa only [TemperedDistribution.laplacian_apply_apply,Lp.toTemperedDistribution_apply] using! ht

theorem fourier_test (ε : ℝ) (u v : State)
    (h : -(ε:ℂ)^2 • Δ (u : 𝓢'(Plane,ℂ)) = (v : 𝓢'(Plane,ℂ)))
    (φ : 𝓢(Plane,ℂ)) :
    (∫ ξ, φ ξ * ((P1S4Resolvent.energy ε ξ:ℂ) * (𝓕 u : State) ξ)) =
      ∫ ξ, φ ξ * (𝓕 v : State) ξ := by
  have ht := congrArg (fun f : 𝓢'(Plane,ℂ) => 𝓕 f) h
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_apply,
    ← Complex.coe_smul (-(2 * π) ^ 2),FourierTransform.fourier_smul,
    FourierTransform.fourier_smul,FourierTransform.fourier_fourierInv_eq,
    Lp.fourier_toTemperedDistribution_eq,Lp.fourier_toTemperedDistribution_eq] at ht
  have he := congrArg (fun T : 𝓢'(Plane,ℂ) => T φ) ht
  have hg : (fun y : Plane => ((‖y‖^2:ℝ):ℂ)).HasTemperateGrowth := by fun_prop
  have hsm (s : ℂ) (T : 𝓢'(Plane,ℂ)) : (s • T) φ = s * T φ := rfl
  simp only [hsm,TemperedDistribution.smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply,SchwartzMap.smulLeftCLM_apply_apply hg,smul_eq_mul,
    ← integral_const_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [P1S4Resolvent.energy,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  ring

theorem weak_laplace : WeakLaplace := by
  intro ε _ u v h
  have hu : LocallyIntegrable (fun ξ => (P1S4Resolvent.energy ε ξ:ℂ) * (𝓕 u : State) ξ) volume :=
    ((Lp.memLp (𝓕 u : State)).locallyIntegrable (by norm_num)).continuous_mul
      (by unfold P1S4Resolvent.energy; fun_prop)
  have hv := (Lp.memLp (𝓕 v : State)).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro g hg hk
  have ht : HasCompactSupport (Complex.ofRealCLM ∘ g) := hk.comp_left Complex.ofReal_zero
  let φ := ht.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  simp only [Complex.real_smul]
  exact fourier_test ε u v (distributional_laplace ε u v h) φ

#print axioms weak_laplace
end Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
end

