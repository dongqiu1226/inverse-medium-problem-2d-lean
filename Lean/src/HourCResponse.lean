import HourCMicrolocal

/-!
Identify the ordinary, unshifted commutator from its action on the
weak domain. Uniqueness uses density, independently of any choice
of an algebraic extension of the differential operator.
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

variable {w : Window J} {D E : P1Off.Op X} {a b : Symbols M c}

def Responds (bg : M.Background) (hc : 0 < c) (w : Window J) (a : Symbols M c)
    (D : P1Off.Op X) :=
  Continuous D ∧ ∀ x g : X, Graph M w.k⁻¹ x g →
    action M w.k⁻¹ (quantize bg hc w a x) - quantize bg hc w a g = w.k⁻¹ • D x

theorem Responds.add (h : Responds bg hc w a D) (k : Responds bg hc w b E) :
    Responds bg hc w (a+b) (D+E) := by
  refine ⟨h.1.add k.1,?_⟩
  intro x g hx
  simp only [map_add,LinearMap.add_apply,smul_add]
  rw [← h.2 x g hx,← k.2 x g hx]
  abel

theorem Responds.smul (h : Responds bg hc w a D) (s : ℝ) :
    Responds bg hc w (s • a) (s • D) := by
  refine ⟨continuous_const.smul h.1,?_⟩
  intro x g hx
  simp only [map_smul,LinearMap.smul_apply]
  rw [← smul_sub,h.2 x g hx,smul_comm]

theorem Responds.unique (data : BackgroundData M F B)
    (h : Responds bg hc w a D) (k : Responds bg hc w a E) : D = E := by
  apply LinearMap.ext
  refine congrFun (test_dense.equalizer h.1 k.1 ?_)
  funext f
  let g := differential insertTest (freeDifferential w.k⁻¹) (baseOp area coordinates M) f
  have hx : Graph M w.k⁻¹ (insertTest f) g := by
    intro i
    exact TestSpace.symmetry (disk_inverse data.fundamental (inv_pos.mpr w.kpos)
      (radial_integrable_full data.fundamental (inv_pos.mpr w.kpos))
      (data.represents _ (window_k w))) (self_base area coordinates M) i f
  have he := (h.2 _ _ hx).symm.trans (k.2 _ _ hx)
  have hs := congrArg (fun x : X => w.k • x) he
  simpa only [Function.comp_apply,smul_inv_smul₀ w.kpos.ne'] using hs

/-- [Z] Left composition with a differential operator. For any
compact momentum amplitude q, the ordinary commutator divided by h
is of order zero. This is an identity of operators on the weak
domain, without either a translated frequency or a mode inversion. -/
def OrdinaryOrder : Prop :=
  ∀ {M : Model ℂ} (bg : M.Background) {c : ℝ} (hc : 0 < c)
    {J l : ℕ} {f : Window J → Symbols M c}, Size (diskJets M c) l 0 f →
    ∃ T : Operators J Directions X, OrderZero M l T ∧
      ∀ w : Window J, ∀ x g : X, Graph M w.k⁻¹ x g →
      Graph M w.k⁻¹ (quantize bg hc w (f w) x)
        (quantize bg hc w (f w) g + w.k⁻¹ • T w x)

theorem ordinary_response (ord : OrdinaryOrder) (bg : M.Background) (hc : 0 < c)
    {f : Window J → Symbols M c} (hf : Size (diskJets M c) l 0 f) :
    ∃ T : Operators J Directions X, OrderZero M l T ∧
      ∀ w, Responds bg hc w (f w) (T w) := by
  obtain ⟨T,hT,h⟩ := ord bg hc hf
  refine ⟨T,hT,?_⟩
  intro w
  constructor
  · obtain ⟨L,hL⟩ := hT.1 w
    rw [← hL]
    exact L.continuous
  intro x g hx
  rw [action_spec M _ _ _ (h w x g hx),add_sub_cancel_left]

def Readable (M : Model ℂ) (w : Window J) (D : P1Off.Op X) :=
  ∃ g : Full, Lives (tsupport M.χ) g ∧ Reads w D g

theorem OrderZero.read (hT : OrderZero M l T) (w : Window J) : Readable M w (T w) := by
  obtain ⟨_,g,hg,hr,_⟩ := hT
  exact ⟨g w,hg w,hr w⟩

theorem responds_exists (ord : OrdinaryOrder) (bg : M.Background) (hc : 0 < c)
    (w : Window J) (a : Symbols M c) :
    ∃ D : P1Off.Op X, Responds bg hc w a D ∧ Readable M w D := by
  let f := fun z : Window J => if z = w then a else 0
  have hf : Size (diskJets M c) 0 0 f := by
    apply (size_zero _ _ _).congr
    refine ⟨w.N+1,?_⟩
    intro z hz
    have hne : z ≠ w := fun h => by rw [h] at hz; linarith
    simp only [f,if_neg hne]
  obtain ⟨T,hT,h⟩ := ordinary_response ord bg hc hf
  exact ⟨T w,by simpa only [f,if_pos rfl] using h w,hT.read w⟩



def response (ord : OrdinaryOrder) (bg : M.Background) (hc : 0 < c) (w : Window J) (a : Symbols M c) :=
  Classical.choose (responds_exists ord bg hc w a)

theorem response_spec (ord : OrdinaryOrder) (bg : M.Background) (hc : 0 < c) (w : Window J) (a : Symbols M c) :
    Responds bg hc w a (response ord bg hc w a) :=
  (Classical.choose_spec (responds_exists ord bg hc w a)).1

theorem response_reads (ord : OrdinaryOrder) (bg : M.Background) (hc : 0 < c) (w : Window J) (a : Symbols M c) :
    Readable M w (response ord bg hc w a) :=
  (Classical.choose_spec (responds_exists ord bg hc w a)).2

theorem response_order (ord : OrdinaryOrder) (bg : M.Background) (hc : 0 < c) (data : BackgroundData M F B)
    {f : Window J → Symbols M c} (hf : Size (diskJets M c) l 0 f) :
    OrderZero M l (fun w => response ord bg hc w (f w)) := by
  obtain ⟨T,hT,h⟩ := ordinary_response ord bg hc hf
  have he : (fun w => response ord bg hc w (f w)) = T :=
    funext (fun w => Responds.unique data (response_spec ord bg hc w (f w)) (h w))
  rwa [he]

#print axioms Responds.unique
#print axioms response_order
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
