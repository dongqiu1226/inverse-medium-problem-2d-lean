import HourCUniform
import ModeAssembly

/-!
Actual disk modulations, both input harmonics, the physical resolvent
and the off-axis projection. The matrix channel is indexed by both
angles and the same real frequency window as OffAxisBridge.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
open Helmholtz.Instability.RealWindow
open Helmholtz.Instability.Strip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

abbrev X := Waves area
abbrev Directions := Angle × Angle
abbrev Window (J : ℕ) := Point J Directions

def multiply (q : C(Disk,ℂ)) : P1Off.Op X :=
  ((pointwise area q).restrictScalars ℝ).toLinearMap

theorem multiply_apply (q : C(Disk,ℂ)) (v : X) :
    (multiply q v : Disk → ℂ) =ᵐ[area] fun z => q z * v z :=
  pointwise_ae area q v

theorem compose (q p : C(Disk,ℂ)) : (multiply q).comp (multiply p) = multiply (q*p) := by
  apply LinearMap.ext
  intro v
  change multiply q (multiply p v) = _
  apply Lp.ext
  filter_upwards [multiply_apply q (multiply p v),multiply_apply p v,
    multiply_apply (q*p) v] with z hq hp h
  rw [hq,hp,h,ContinuousMap.mul_apply,mul_assoc]

theorem one : multiply 1 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  change multiply 1 v = v
  apply Lp.ext
  filter_upwards [multiply_apply 1 v] with z hz
  simpa only [ContinuousMap.one_apply,one_mul] using hz

variable (M : Model ℂ)

def character (N : ℝ) (a : ℤ) : C(Disk,ℂ) :=
  ⟨fun z => Complex.exp (((a:ℂ)*((N * M.ℓ (coordinates z) : ℝ):ℂ)) * Complex.I),
    by fun_prop⟩

def halfEnvelope : C(Disk,ℂ) :=
  ⟨fun z => (envelope M (coordinates z) : ℂ) / 2,by fun_prop⟩

theorem character_zero (N : ℝ) : character M N 0 = 1 := by
  apply ContinuousMap.ext
  intro z
  simp [character]

theorem character_add (N : ℝ) (a b : ℤ) :
    character M N a * character M N b = character M N (a+b) := by
  apply ContinuousMap.ext
  intro z
  simp only [character,ContinuousMap.mul_apply,ContinuousMap.coe_mk,
    Int.cast_add,add_mul,Complex.exp_add]

theorem phase_bound (N : ℝ) (a : ℤ) (u : X) :
    ‖multiply (character M N a) u‖ ≤ ‖u‖ := by
  have he : ∀ z, ‖character M N a z‖ ≤ 1 := by
    intro z
    change ‖Complex.exp (((a:ℂ)*((N * M.ℓ (coordinates z) : ℝ):ℂ)) * Complex.I)‖ ≤ 1
    rw [← Complex.ofReal_intCast,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have h := pointwise_bound area (character M N a) zero_le_one he
  exact ((pointwise area (character M N a)).le_opNorm u).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg u))

theorem positive_harmonic (N : ℝ) :
    (multiply (character M N 1)).comp (multiply (halfEnvelope M)) = harmonic M N := by
  rw [compose]
  change multiply _ = multiply (harmonicValue M N)
  congr 1
  apply ContinuousMap.ext
  intro z
  simp only [character,halfEnvelope,harmonicValue,ContinuousMap.mul_apply,
    ContinuousMap.coe_mk,Int.cast_one,one_mul]
  ring

theorem negative_harmonic (N : ℝ) :
    (multiply (character M N (-1))).comp (multiply (halfEnvelope M)) = harmonic M (-N) := by
  rw [compose]
  change multiply _ = multiply (harmonicValue M (-N))
  congr 1
  apply ContinuousMap.ext
  intro z
  simp only [character,halfEnvelope,harmonicValue,ContinuousMap.mul_apply,
    ContinuousMap.coe_mk,Int.cast_neg,Int.cast_one,neg_mul,one_mul,Complex.ofReal_neg]
  ring

variable {J : ℕ}

structure LocalClass (J : ℕ) where
  localOp : ℕ → Operators J Directions X → Prop
  base : localOp 0 (fun _ => multiply (halfEnvelope M))
  zero : ∀ l, localOp l (fun _ => 0)
  add : ∀ l A B, localOp l A → localOp l B → localOp l (fun w => A w + B w)
  sub : ∀ l A B, localOp l A → localOp l B → localOp l (fun w => A w - B w)
  mul : ∀ l m A B, localOp l A → localOp m B → localOp (l+m) (fun w => (A w).comp (B w))

def diskAlgebra (B : LocalClass M J) : RealWindow.Algebra J Directions X where
  Z a w := multiply (character M w.N a)
  amp _ := multiply (halfEnvelope M)
  unit w := by rw [character_zero,one]
  group a b w := by rw [compose,character_add]
  commute a w := by rw [compose,compose,mul_comm]
  localOp := B.localOp
  base := B.base
  zero := B.zero
  add := B.add
  sub := B.sub
  mul := B.mul

variable (F : ℝ → DiskOp) (A : Op ℂ LocalOp) (q : Bool → Slice ℂ)

def diskChannel (P : Operators J Directions X) : RealWindow.Channel J Directions X where
  P := P
  G w := (R M (F w.k)).restrictScalars ℝ
  C w := probeAt M w.k (F w.k) w.aux.1
  u w := offAxis M w.k (F w.k) A (q false) (q true) w.aux.2

theorem actual_modes {B : LocalClass M J} {P : Operators J Directions X}
    {L : RealWindow.Flow (diskAlgebra M B) (diskChannel M F A q P)}
    {S I : Type} [AddCommGroup S] [Module ℝ S]
    {p : OffAxis.Jets S I} {c radius : ℝ} {hp : OffAxis.Chart p c radius}
    (K : Calculus L hp) (n : ℕ) (b : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ x y,
    ∀ j ≤ n, LocalModes M N k (F k) x
      (offAxis M k (F k) A (q false) (q true) y) j (N^(-b)) := by
  obtain ⟨T,hT⟩ := uniform_concrete K n b
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with N ht hn
  intro k hk x y j hj
  let w : Window J := ⟨N,k,(x,y),hn,hk.1,hk.2⟩
  have he := hT w ht j hj
  change Concrete ((R M (F k)).restrictScalars ℝ) (probeAt M k (F k) x)
    ((multiply (character M N 1)).comp (multiply (halfEnvelope M)))
    ((multiply (character M N (-1))).comp (multiply (halfEnvelope M)))
    (offAxis M k (F k) A (q false) (q true) y) j (N^(-b)) at he
  rw [positive_harmonic,negative_harmonic] at he
  exact he

#print axioms phase_bound
#print axioms actual_modes
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
