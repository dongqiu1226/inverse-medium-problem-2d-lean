import FinishCrossStaticComplexOperators

/-! main.tex 952–1028, class C.
The complex combination commutes with the actual short time
integral. The input sign is opposite to the output sign. For the two
spatial inputs the h² factors in Decodes are removed before integrating. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension
open MeasureTheory Set Filter
open scoped ContDiff Topology Real
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Actual (Pure restricted core core_freezing twist)
open Helmholtz.P1ShortJoin (integrated)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.ShellGain.Measured
open Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram
set_option maxHeartbeats 1600000

variable {W U V : Kernel} {h T : ℝ} {a χ : ℝ → ℝ} {m n : ℝ → Plane → ℝ}
    {B J E F : CSymbol} {L : Plane → ℝ}

theorem joint_splice (u : joint W) (v : joint V) (z : ℂ) : joint (splice z W V) :=
  (show Continuous (fun p : ℝ × Plane × Plane => W p.1 p.2.1 p.2.2) from u).sub
    (continuous_const.mul (show Continuous (fun p : ℝ × Plane × Plane =>
      V p.1 p.2.1 p.2.2) from v))

theorem piece_left (ha : Continuous a) (u : joint W) (v : joint U) (p : joint V) (z : ℂ) :
    piece h T a (splice z W U) V = splice z (piece h T a W V) (piece h T a U V) := by
  funext x y
  have he : pieceIntegrand h a (splice z W U) V x y =
      fun t => pieceIntegrand h a W V x y t - z * pieceIntegrand h a U V x y t := by
    funext t
    simp only [pieceIntegrand,ComplexGram.splice,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold piece
  rw [he,integral_sub (piece_integrable h T ha u p x y)
    ((piece_integrable h T ha v p x y).const_mul z),integral_const_mul] <;> rfl

theorem piece_right (ha : Continuous a) (u : joint W) (v : joint U) (p : joint V) (z : ℂ) :
    piece h T a W (splice z U V) = splice z (piece h T a W U) (piece h T a W V) := by
  funext x y
  have he : pieceIntegrand h a W (splice z U V) x y =
      fun t => pieceIntegrand h a W U x y t - z * pieceIntegrand h a W V x y t := by
    funext t
    simp only [pieceIntegrand,ComplexGram.splice,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold piece
  rw [he,integral_sub (piece_integrable h T ha u v x y)
    ((piece_integrable h T ha u p x y).const_mul z),integral_const_mul] <;> rfl

def joinRow (z : ℂ) (v : Bool → Kernel) : Kernel := splice z (v false) (v true)

theorem piece_pair {w v : Bool → Kernel} (ha : Continuous a) (hw : ∀ i, joint (w i))
    (hv : ∀ i, joint (v i)) (z : ℂ) :
    piece h T a (joinRow z w) (joinRow z v) =
      splice z (splice z (piece h T a (w false) (v false)) (piece h T a (w false) (v true)))
        (splice z (piece h T a (w true) (v false)) (piece h T a (w true) (v true))) := by
  unfold joinRow
  rw [piece_left ha (hw _) (hw _) (joint_splice (hv _) (hv _) z),
    piece_right ha (hw false) (hv _) (hv _),piece_right ha (hw true) (hv _) (hv _)]

def row (m : ℝ → Plane → ℝ) (B E : CSymbol) (χ : ℝ → ℝ) (h : ℝ) : Kernel :=
  joinRow (-Complex.I) fun i => joinRow Complex.I fun j =>
    fieldKernel m (part B i) (part E j) χ h

theorem phase_piece (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : CPure B) (hj : CPure J) (he : CPure E) (hf : CPure F)
    (ha : Continuous a) (T : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      piece h T a (row m B E χ h) (row n J F χ h) =
        combine (fun i j k l =>
          Late.partK m n (part B i) (part J j) (part E k) (part F l) χ a T h) := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    Late.mixed_joint hm (pure_component hb i) (pure_component he j) H,
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
    Late.mixed_joint hn (pure_component hj i) (pure_component hf j) H] with h hu hv
  let w := fun i j => fieldKernel m (part B i) (part E j) χ h
  let v := fun i j => fieldKernel n (part J i) (part F j) χ h
  have hw (i) : joint (joinRow Complex.I (w i)) := joint_splice (hu i _) (hu i _) _
  have hy (i) : joint (joinRow Complex.I (v i)) := joint_splice (hv i _) (hv i _) _
  have heq (i j) := piece_pair (h:=h) (T:=T) (w:=w i) (v:=v j) ha (hu i) (hv j) Complex.I
  unfold row
  rw [piece_pair ha hw hy (-Complex.I),heq,heq,heq,heq] <;> rfl

def spatialRow (m : ℝ → Plane → ℝ) (b : Symbol) (χ : ℝ → ℝ) (L : Plane → ℝ) (h : ℝ) :
    Kernel := fun t x y => ((h:ℂ)^2)⁻¹ * core m b χ h x y (t/(2*π*h)) * (L y:ℂ)

def masked (m : ℝ → Plane → ℝ) (B : CSymbol) (χ : ℝ → ℝ) (L : Plane → ℝ) (h : ℝ) :
    Kernel := joinRow (-Complex.I) fun i => spatialRow m (part B i) χ L h

theorem joint_spatial {b : Symbol} (hm : Smoothing m) (H : Profile χ) (hb : Pure b)
    (hl : Continuous L) : ∀ᶠ h in 𝓝[>] (0:ℝ), joint (spatialRow m b χ L h) := by
  filter_upwards [(core_freezing hm H hb).1] with h hc
  let g := fun z : ℝ × Plane × Plane => (z.2,z.1/(2*π*h))
  have hg : Continuous g := by fun_prop
  exact (continuous_const.mul (hc.1.comp hg)).mul
    (Complex.continuous_ofReal.comp (hl.comp (continuous_snd.comp continuous_snd)))

theorem time_change (hh : 0 < h) (ha : ∀ t, a t ≠ 0 → |t| ≤ T)
    (b d : Symbol) (x y : Plane) :
    integrated (restricted m n b d χ (fun z => (L z:ℂ)) (cyclic a)) h (x,y) =
      piece h T a (spatialRow m b χ L h) (spatialRow n d χ L h) x y := by
  let G := pieceIntegrand h a (spatialRow m b χ L h) (spatialRow n d χ L h) x y
  have hz : ∀ t ∉ Icc (-T) T, G t = 0 := by
    intro t ht
    have h₀ : a t = 0 := by
      by_contra hn
      exact ht (abs_le.mp (ha t hn))
    simp [G,pieceIntegrand,h₀]
  have hp : 0 < 2*π*h := by positivity
  have hc : (∫ t, G t) = ((2*π*h:ℝ):ℂ) * ∫ s, G (2*π*h*s) := by
    rw [Measure.integral_comp_mul_left G (2*π*h),abs_of_pos (inv_pos.mpr hp),
      Complex.real_smul,Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  change ((h⁻¹^2:ℝ):ℂ) * (∫ s, restricted m n b d χ (fun z => (L z:ℂ)) (cyclic a) h x y s) =
    ∫ t in Icc (-T) T, G t
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,hc,← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht : 2*π*h*s/(2*π*h) = s := by field_simp
  simp only [restricted,P1S4Short.cut,twist,cyclic,id_eq,G,pieceIntegrand,spatialRow,
    show 2*π*(h*s) = 2*π*h*s by ring,neg_div,ht]
  push_cast
  field_simp
  <;> ring

theorem spatial_piece (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : CPure B) (hj : CPure J) (hl : Continuous L)
    (ha : Continuous a) (hs : ∀ t, a t ≠ 0 → |t| ≤ T) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      piece h T a (masked m B χ L h) (masked n J χ L h) =
        outputs (fun i j x y => integrated (restricted m n (part B i) (part J j) χ
          (fun z => (L z:ℂ)) (cyclic a)) h (x,y)) := by
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr fun i =>
    joint_spatial hm H (pure_component hb i) hl,eventually_all.mpr fun i =>
    joint_spatial hn H (pure_component hj i) hl] with h hh hu hv
  have he (i j) : (fun x y => integrated (restricted m n (part B i) (part J j) χ
      (fun z => (L z:ℂ)) (cyclic a)) h (x,y)) =
      piece h T a (spatialRow m (part B i) χ L h) (spatialRow n (part J j) χ L h) := by
    funext x y
    exact time_change hh hs _ _ x y
  unfold masked outputs
  rw [piece_pair ha hu hv (-Complex.I),← he false false,← he false true,
    ← he true false,← he true true]

#print axioms joint_splice
#print axioms piece_left
#print axioms piece_right
#print axioms piece_pair
#print axioms phase_piece
#print axioms joint_spatial
#print axioms time_change
#print axioms spatial_piece
end Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension
end
