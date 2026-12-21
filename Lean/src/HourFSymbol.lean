import HourFReadout

/-! All Weyl commutator coefficients vanish near the characteristic
set in the plateau. At every order the potential and the momentum
gate depend on disjoint coordinate directions. This includes mixed
derivatives without any assumption about a finite truncation order. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

def unitVec (i : Bool) : ℂ := if i then Complex.I else 1

def partials (f : ℂ → ℝ) : List Bool → ℂ → ℝ
  | [] => f
  | i::is => fun z => deriv (fun s : ℝ => partials f is (z+s • unitVec i)) 0

def Invariant (f : ℂ → ℝ) (i : Bool) := ∀ z : ℂ, ∀ s : ℝ, f (z+s • unitVec i) = f z

variable {f g : ℂ → ℝ} {i : Bool} {z : ℂ}

theorem partial_congr (is : List Bool) (h : f =ᶠ[𝓝 z] g) :
    partials f is z = partials g is z := by
  induction is generalizing z with
  | nil => exact h.eq_of_nhds
  | cons j js ih =>
    rw [partials,partials]
    apply Filter.EventuallyEq.deriv_eq
    have ht : Tendsto (fun s : ℝ => z+s • unitVec j) (𝓝 0) (𝓝 z) := by
      simpa only [zero_smul,add_zero] using
        ((show Continuous (fun s : ℝ => z+s • unitVec j) by fun_prop).tendsto (0:ℝ))
    filter_upwards [ht.eventually (eventually_eventually_nhds.mpr h)] with s hs
    exact ih hs

theorem Invariant.iter (hf : Invariant f i) (is : List Bool) : Invariant (partials f is) i := by
  induction is with
  | nil => exact hf
  | cons j js ih =>
    intro z s
    simp only [partials]
    have he : (fun t : ℝ => partials f js (z+s • unitVec i + t • unitVec j)) =
        fun t : ℝ => partials f js (z+t • unitVec j) := by
      funext t
      rw [add_right_comm,ih]
    rw [he]

theorem Invariant.vanish (hf : Invariant f i) {is : List Bool} (hi : i ∈ is) :
    partials f is = 0 := by
  induction is with
  | nil => simp at hi
  | cons j js ih =>
    funext z
    rw [partials]
    rcases List.mem_cons.mp hi with he|he
    · subst j
      have hh : (fun s : ℝ => partials f js (z+s • unitVec i)) =
          fun _ : ℝ => partials f js z := funext (hf.iter js z)
      change deriv (fun s : ℝ => partials f js (z+s • unitVec i)) 0 = 0
      rw [hh]
      simp
    · simp [ih he]

def ZeroBrackets (M : Model ℂ) (q : Slice ℂ) (x : ℂ × ℂ) :=
  (∀ i, partials (fun z => q (z,x.2)) [i] x.1 = 0) ∧
  (∀ is : List Bool, is ≠ [] →
    partials M.r is x.1 * partials (fun ξ => q (x.1,ξ)) is x.2 = 0)

theorem local_brackets {M : Model ℂ} {q : Slice ℂ} {x : ℂ × ℂ}
    {U V : ℂ → ℝ} (hU : Invariant U false) (hV : Invariant V true)
    (hM : M.r =ᶠ[𝓝 x.1] U) (hq : ∀ᶠ y in 𝓝 x, q y = V y.2) :
    ZeroBrackets M q x := by
  have hs : (fun z => q (z,x.2)) =ᶠ[𝓝 x.1] (fun _ => V x.2) :=
    (show Tendsto (fun z : ℂ => (z,x.2)) (𝓝 x.1) (𝓝 x) from
      tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hq
  have ht : (fun ξ => q (x.1,ξ)) =ᶠ[𝓝 x.2] V :=
    (show Tendsto (fun ξ : ℂ => (x.1,ξ)) (𝓝 x.2) (𝓝 x) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hq
  constructor
  · intro i
    rw [partial_congr _ hs]
    simp [partials]
  intro is hn
  rw [partial_congr _ hM,partial_congr _ ht]
  cases is with
  | nil => exact (hn rfl).elim
  | cons i is =>
    cases i with
    | false => rw [hU.vanish (is:=false::is) (by simp),Pi.zero_apply,zero_mul]
    | true => rw [hV.vanish (is:=true::is) (by simp),Pi.zero_apply,mul_zero]

variable {r p : ℕ} {h : LensData r p} {x : ℂ × ℂ}

theorem plateau_open (h : LensData r p) : IsOpen {z | plateau h z} :=
  strip_open _ _ _ _ _

theorem characteristic_size (hc : (medium h).Char x) : ‖x.2‖ ≤ 1 := by
  unfold Model.Char at hc
  nlinarith [((disk_margin h).1.range x.1).2]

theorem select_brackets (δ : ℝ) (rev : Bool) (hz : plateau h x.1)
    (hc : (medium h).Char x) :
    ∀ᶠ y in 𝓝 x, ZeroBrackets (medium h) (select δ rev) y := by
  have hs := select_axis δ rev (compact_axis h hz) (characteristic_size hc)
  have hn : ∀ᶠ y in 𝓝 x, plateau h y.1 :=
    continuous_fst.continuousAt.eventually ((plateau_open h).mem_nhds hz)
  let U := fun z : ℂ => latitude (frequency r*z.im)^2 - 1
  let V := fun ξ : ℂ => gate δ rev ξ.re
  have hu : Invariant U false := by
    intro z s
    simp [U,unitVec,Complex.smul_im]
  have hv : Invariant V true := by
    intro z s
    simp [V,unitVec,Complex.smul_re]
  filter_upwards [hn,eventually_eventually_nhds.mpr hs] with y hy hh
  refine local_brackets hu hv ?_ hh
  filter_upwards [(plateau_open h).mem_nhds hy] with z hz
  unfold U latitude
  linarith [profile_disk h hz]

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
