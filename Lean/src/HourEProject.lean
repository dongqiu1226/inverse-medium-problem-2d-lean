import HourEMask
import HourLowPrior

/-! Single-frequency ray inversion. Truncate once and use its
Plancherel and inverse-integral realizations, including for the
regularizing error. The inverse L² estimate only uses the high
frequency L∞ bound on the physical support. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.Simple.Diff (regular energy_transfer)
open Helmholtz.P1S5Flow (supportCost supportCost_pos)
open Helmholtz.Nontrapping (mediumDifference uniform_of_pointwise signal_energy)
open MeasureTheory Set Filter FourierTransform
open scoped Real
set_option maxHeartbeats 2500000

variable {s : Survey} {R C B β ε A : ℝ} {l : ℕ} {a b : Medium} {F G : SpectrumE}

def budgetE (l : ℕ) : ℝ := 2^(l+1)
theorem budgetE_pos (l : ℕ) : 0 < budgetE l := by unfold budgetE; positivity

theorem maskE_band (l : ℕ) (hr : 0 < R) : BandE (maskE l R) (budgetE l) R :=
  totalE_band hr (l+1)

theorem maskE_support (l : ℕ) (hr : 0 < R) (F : SpectrumE) (ξ : Plane)
    (h : R ≤ ‖ξ‖) : (maskE l R*F) ξ = 0 := by
  rw [Pi.mul_apply,(maskE_band l hr).support ξ h,zero_mul]

structure FilterE (s : Survey) (C : ℝ) where
  op : InData s.b →ₗ[ℝ] SpectrumE
  low : ∀ g, MassE (op g) negativeE (C*‖g‖)

def FilterE.scaled (q : FilterE s C) (l : ℕ) (R : ℝ) : InData s.b →ₗ[ℝ] SpectrumE where
  toFun g := maskE l R*q.op g
  map_add' := by intro u v; rw [map_add,mul_add]
  map_smul' := by
    intro t u
    simp only [map_smul,RingHom.id_apply,mul_smul_comm]

def FilterE.map (q : FilterE s C) (l : ℕ) (R : ℝ) : SpectralMapE (InData s.b) :=
  if h : 1 ≤ R then
    have hp := zero_lt_one.trans_le h
    have hi (g : InData s.b) := ((maskE_band l hp).low h (q.low g)).2
    ⟨q.scaled l R,fun g => (hi g).meas,
      fun g => (energyE_sup hp (hi g) (maskE_support l hp _)).1,fun g => (hi g).plain.1⟩
  else
    ⟨0,fun _ => measurable_const,fun _ => integrable_zero _ _ _,fun _ => by simp⟩

theorem FilterE.formula (q : FilterE s C) (l : ℕ) (hr : 1 ≤ R) (g : InData s.b) :
    (q.map l R).op g = maskE l R*q.op g := by
  unfold FilterE.map
  rw [dif_pos hr] <;> rfl

theorem FilterE.low_pair (q : FilterE s C) (l : ℕ) (hr : 1 ≤ R) (g : InData s.b) :
    ‖(q.map l R).project g‖ ≤
      Real.sqrt (1+2*π)*R^((1:ℝ)/2)*(budgetE l*(C*‖g‖)) ∧
    ∀ x, ‖(q.map l R).eval x g‖ ≤
      bernsteinE*(1+2*π)*R^((3:ℝ)/2)*(budgetE l*(C*‖g‖)) := by
  have hp := zero_lt_one.trans_le hr
  have h : MassE ((q.map l R).op g) negativeE (budgetE l*(C*‖g‖)) ∧
      MassE ((q.map l R).op g) positiveE ((1+2*π)*R*(budgetE l*(C*‖g‖))) := by
    rw [q.formula l hr]
    exact (maskE_band l hp).low hr (q.low g)
  constructor
  · refine ((q.map l R).middle h.1 h.2).trans_eq ?_
    let U := budgetE l*(C*‖g‖)
    have hu : 0 ≤ U := h.1.pos
    change Real.sqrt (U*((1+2*π)*R*U)) = _*U
    rw [show U*((1+2*π)*R*U) = (1+2*π)*R*U^2 by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq hu,← Real.sqrt_eq_rpow]
  intro x
  refine (inverseE_sup hp h.2 (by rw [q.formula l hr]; exact maskE_support l hp _) x).trans_eq ?_
  rw [show (3:ℝ)/2 = 1/2+1 by ring,Real.rpow_add hp,Real.rpow_one]
  ring

theorem FilterE.high_pair (q : FilterE s C) (l : ℕ) (hr : 1 ≤ R) {g : InData s.b}
    (h : MassE (q.op g) positiveE B) :
    ‖(q.map l R).project g‖ ≤ budgetE l*Real.sqrt (C*‖g‖*B) ∧
    ∀ x, ‖(q.map l R).eval x g‖ ≤ bernsteinE*R^((1:ℝ)/2)*(budgetE l*B) := by
  have hp := zero_lt_one.trans_le hr
  have h₁ : MassE ((q.map l R).op g) negativeE (budgetE l*(C*‖g‖)) := by
    rw [q.formula l hr]
    exact ((maskE_band l hp).low hr (q.low g)).1
  have h₂ : MassE ((q.map l R).op g) positiveE (budgetE l*B) := by
    rw [q.formula l hr]
    exact (maskE_band l hp).high h
  refine ⟨((q.map l R).middle h₁ h₂).trans_eq ?_,fun x =>
    inverseE_sup hp h₂ (by rw [q.formula l hr]; exact maskE_support l hp _) x⟩
  rw [mul_mul_mul_comm,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (budgetE_pos l).le]

theorem real_transferE (a b : Medium) (v : Contrast) (ha : 0 ≤ A)
    (h : ∀ᵐ x ∂(volume : Measure Plane), |a.n x-b.n x-v x| ≤ A) :
    energyError a b ≤ ‖v‖+supportCost*A := by
  let u := Complex.ofRealCLM.compLp v
  have he : (u : Plane → ℂ) =ᵐ[volume] fun x => (v x:ℂ) :=
    Complex.ofRealCLM.coeFn_compLp _
  have hu : ‖u‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [signal_energy,normRealE]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine (energy_transfer a b u ha ?_).trans (add_le_add hu le_rfl)
  filter_upwards [he,h] with x hx ht
  rw [hx]
  change ‖((a.n x-b.n x:ℝ):ℂ) - (v x:ℂ)‖ ≤ A
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact ht

theorem FilterE.inverse (q : FilterE s C) (hr : 1 ≤ R) (hb : 0 < β)
    (ht : β ≤ 1) (he : 0 ≤ ε) (ha : a ∈ regular l β ε) (hd : b ∈ regular l β ε)
    (h : MassE G positiveE B) (hp : 𝓕 (mediumDifference a b) = q.op (datum s a b) + G) :
    energyError a b ≤ ‖(q.map l R).project (datum s a b)‖ + budgetE l*B +
      supportCost*highPriceE l ε*R^(-((l:ℝ)+β)) ∧
    ∀ x, |a.n x-b.n x| ≤ |(q.map l R).eval x (datum s a b)| +
      bernsteinE*R^((1:ℝ)/2)*(budgetE l*B) + highPriceE l ε*R^(-((l:ℝ)+β)) := by
  have hR := zero_lt_one.trans_le hr
  let T := q.map l R
  let d := datum s a b
  let S := maskE l R * G
  have hs : MassE S positiveE (budgetE l*B) := (maskE_band l hR).high h
  have hs' := maskE_support l hR G
  have hi := (energyE_sup hR hs hs').1
  obtain ⟨v,hv,hv'⟩ := inverseE_mem hi hs.plain.1 hs.meas
  have hsize := le_of_sq_le_sq (hv'.trans hs.plain.2) hs.pos
  have herr (x : Plane) : |a.n x-b.n x-(T.eval x d+inverseE S x)| ≤
      highPriceE l ε*R^(-((l:ℝ)+β)) := by
    have he' : maskE l R*𝓕 (mediumDifference a b) = T.op d + S := by
      rw [hp,mul_add,show T.op d = _ from q.formula l hr d]
    have hx := maskE_error hR hb ht he ha hd x
    rw [he',inverseE_add (T.first d) hi] at hx
    exact hx
  constructor
  · have hu := highPriceE_nn l he
    have hv₁ : (T.project d : Plane → ℝ) =ᵐ[volume] fun x => T.eval x d := (T.rep d).1
    rw [mul_assoc supportCost]
    refine (real_transferE a b (T.project d+v)
      (show 0 ≤ highPriceE l ε*R^(-((l:ℝ)+β)) by positivity) ?_).trans ?_
    · filter_upwards [hv₁,hv,Lp.coeFn_add (T.project d) v] with x hx hy hz
      rw [hz,Pi.add_apply,hx,hy]
      exact herr x
    exact add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hsize)) le_rfl
  intro x
  have hh := inverseE_sup hR hs hs' x
  rw [Real.norm_eq_abs] at hh
  refine (abs_le.mpr ?_)
  change -(|T.eval x d| + bernsteinE*R^((1:ℝ)/2)*(budgetE l*B) +
    highPriceE l ε*R^(-((l:ℝ)+β))) ≤ a.n x-b.n x ∧
    a.n x-b.n x ≤ |T.eval x d| + bernsteinE*R^((1:ℝ)/2)*(budgetE l*B) +
      highPriceE l ε*R^(-((l:ℝ)+β))
  constructor <;> linarith only [(abs_le.mp (herr x)).1,(abs_le.mp (herr x)).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2,le_abs_self (T.eval x d),neg_le_abs (T.eval x d)]

end Helmholtz.Simple.Upper
end
