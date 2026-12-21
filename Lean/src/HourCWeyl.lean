import HourCOrdinary
import Helmholtz.P1S6WeylSlice

/-!
Vanishing to every order in the Weyl expansion. At the last
symplectically paired differentiation, either the cut symbol is
differentiated transversely to its only argument, or the index is
differentiated in a direction of local translation invariance. Germ
vanishing then survives every subsequent differentiation.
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

open RigidStrip (east north)

def axes : Fin 2 → ℂ := ![east,Complex.I]

def tangentDir (b : Bool) (i : Fin 2) : Phase ℂ :=
  if b then ((0:ℂ),axes i,(0:ℝ)) else (axes i,(0:ℂ),(0:ℝ))

def FlatWord (x : Phase ℂ) (a : Phase ℂ → ℝ) (l : List (Phase ℂ)) :=
  word l a =ᶠ[𝓝 x] (fun _ => 0)

def FlatPair (x : Phase ℂ) (a b : Phase ℂ → ℝ) :=
  ∀ (s : Bool) (i : Fin 2), FlatWord x a [tangentDir s i] ∨ FlatWord x b [tangentDir (!s) i]

variable {x : Phase ℂ} {a b : Phase ℂ → ℝ} {n : ℕ}

theorem FlatWord.prepend {l : List (Phase ℂ)} (h : FlatWord x a l) (v : Phase ℂ) :
    FlatWord x a (v::l) := by
  change ∀ᶠ y in 𝓝 x, word (v::l) a y = 0
  filter_upwards [eventually_eventually_nhds.mpr
    (show ∀ᶠ y in 𝓝 x, word l a y = 0 from h)] with y hy
  have he : word l a =ᶠ[𝓝 y] (fun _ => 0) := hy
  rw [word]
  dsimp only
  rw [he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]

theorem FlatPair.flip (h : FlatPair x a b) : FlatPair x b a := by
  intro s i
  simpa only [Bool.not_not] using (h (!s) i).symm

theorem FlatPair.pair (h : FlatPair x a b) (hn : 0 < n)
    (s : Fin n → Bool) (v : Fin n → Fin 2) :
    FlatWord x a (dirs axes s v) ∨ FlatWord x b (dirs axes (transpose s) v) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simpa only [dirs,List.ofFn_succ,List.ofFn_zero,transpose,tangentDir] using! h (s 0) (v 0)
    | succ n =>
      let s' := fun i : Fin (n+1) => s i.succ
      let v' := fun i : Fin (n+1) => v i.succ
      have e₁ : dirs axes s v = tangentDir (s 0) (v 0) :: dirs axes s' v' := by
        simp only [dirs,List.ofFn_succ,tangentDir,s',v']
      have e₂ : dirs axes (transpose s) v =
          tangentDir (!(s 0)) (v 0) :: dirs axes (transpose s') v' := by
        simp only [dirs,List.ofFn_succ,tangentDir,transpose,s',v']
        rfl
      rw [e₁,e₂]
      exact (ih (by omega) s' v').imp (fun hh => hh.prepend _) (fun hh => hh.prepend _)

theorem FlatPair.vanish (h : FlatPair x a b) (hn : 0 < n) :
    weyl axes n a b x = 0 := by
  rw [weyl]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.sum_eq_zero
  intro s _
  rw [orderedTerm]
  rcases h.pair hn s v with hk | hk
  · have he : word (dirs axes s v) a x = 0 :=
      (show word (dirs axes s v) a =ᶠ[𝓝 x] fun _ => 0 from hk).eq_of_nhds
    rw [he,mul_zero,zero_mul]
  have he : word (dirs axes (transpose s) v) b x = 0 :=
    (show word (dirs axes (transpose s) v) b =ᶠ[𝓝 x] fun _ => 0 from hk).eq_of_nhds
  rw [he,mul_zero]

def principal (M : Model ℂ) : Slice ℂ := fun y => ‖y.2‖^2 - (1 + M.r y.1)

theorem flat_principal {M : Model ℂ}
    (hf : ∀ᶠ z in 𝓝 (pos x), fderiv ℝ M.r z east = 0) :
    FlatWord x (principal M ∘ project) [tangentDir false 0] := by
  let k := fun q : ℂ => ‖q‖^2 - 1
  have hk : ContDiff ℝ ∞ k := (contDiff_id.norm_sq ℝ).sub contDiff_const
  have he : (principal M ∘ project) = (k ∘ mom) - M.r ∘ pos := by
    funext y
    change ‖mom y‖^2 - (1 + M.r (pos y)) = ‖mom y‖^2 - 1 - M.r (pos y)
    ring
  let d := tangentDir false 0
  have hm : mom d = 0 := rfl
  have hp : pos d = east := rfl
  change ∀ᶠ y in 𝓝 x, fderiv ℝ (principal M ∘ project) y d = 0
  filter_upwards [(pos (E := ℂ)).continuous.continuousAt.eventually hf] with y hy
  have h₁ := (hk.differentiable (by simp) (mom y)).hasFDerivAt.comp y
    (mom (E := ℂ)).hasFDerivAt
  have h₂ := (M.sr.differentiable (by simp) (pos y)).hasFDerivAt.comp y
    (pos (E := ℂ)).hasFDerivAt
  rw [he,(h₁.sub h₂).fderiv,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hm,hp,map_zero,hy,sub_zero]

def realMomentum : Phase ℂ →L[ℝ] ℝ := Complex.reCLM.comp mom

theorem flat_scalar {g : ℝ → ℝ} {q : Slice ℂ} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ z in 𝓝 (project x), q z = g z.2.re) {d : Phase ℂ}
    (hd : realMomentum d = 0) :
    FlatWord x (q ∘ project) [d] := by
  have h₁ : ∀ᶠ y in 𝓝 x, (q ∘ project) y = (g ∘ realMomentum) y :=
    (project (E := ℂ)).continuous.continuousAt.eventually he
  change ∀ᶠ y in 𝓝 x, fderiv ℝ (q ∘ project) y d = 0
  filter_upwards [eventually_eventually_nhds.mpr h₁] with y hy
  have he' : q ∘ project =ᶠ[𝓝 y] g ∘ realMomentum := hy
  have hh := (hg.differentiable (by simp) (realMomentum y)).hasFDerivAt.comp y
    realMomentum.hasFDerivAt
  rw [he'.fderiv_eq,hh.fderiv,ContinuousLinearMap.comp_apply,hd,map_zero]

theorem flat_pair {M : Model ℂ} {q : Slice ℂ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hf : ∀ᶠ z in 𝓝 (pos x), fderiv ℝ M.r z east = 0)
    (he : ∀ᶠ z in 𝓝 (project x), q z = g z.2.re) :
    FlatPair x (principal M ∘ project) (q ∘ project) := by
  intro s i
  cases s with
  | true => exact Or.inr (flat_scalar hg he rfl)
  | false =>
    fin_cases i
    · exact Or.inl (flat_principal hf)
    exact Or.inr (flat_scalar hg he rfl)

def Vanishing (M : Model ℂ) (q : Slice ℂ) (x : ℂ × ℂ) :=
  ∀ᶠ y in 𝓝 x, ∀ n : ℕ, 0 < n →
    sliceWeyl axes n (principal M) q y = sliceWeyl axes n q (principal M) y

theorem vanishing_of_flat {M : Model ℂ} {q : Slice ℂ} {g : ℝ → ℝ}
    {x : ℂ × ℂ} (hg : ContDiff ℝ ∞ g)
    (hf : ∀ᶠ z in 𝓝 x.1, fderiv ℝ M.r z east = 0)
    (he : ∀ᶠ z in 𝓝 x, q z = g z.2.re) : Vanishing M q x := by
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_eventually_nhds.mpr hf),
    eventually_eventually_nhds.mpr he] with y hy hz
  intro n hn
  have h := flat_pair (x := pin 0 y) hg hy hz
  rw [sliceWeyl,sliceWeyl,h.vanish hn,h.flip.vanish hn]

#print axioms FlatPair.vanish
#print axioms vanishing_of_flat
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
