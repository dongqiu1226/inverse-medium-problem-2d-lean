import ReleaseB8
import DirectRows41
import LargerRadius

noncomputable section
open Set Filter
open Helmholtz.Data (Plane Medium)
open Helmholtz.Interfaces (SimpleFamily SimpleDisc)
open Helmholtz.HourD
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
namespace Helmholtz.Main.Block41
set_option maxHeartbeats 2500000

/-- The two time orientations of a unit speed geodesic give energy-one
Hamilton trajectories after rescaling by two. Enlarge before taking the
last exit, so the conclusion applies to an arbitrary compact target. -/
theorem simple_nontrapping {n : Medium} {C : ℝ}
    (hs : SimpleDisc n 1) (hc : Coefficient n.n C) (hb : Bounds n.n C) :
    Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping n.n := by
  intro z hz he K hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Plane => x) K)
  have hf := Helmholtz.HourD.exterior n
  have hl := (simple_exit hs hb).enlarge hc hf (le_max_left 1 R)
  have far : flatOutside n.n (max 1 R) := fun x hx => hf x ((le_max_left _ _).trans_lt hx)
  have exit (s : ℝ) (hsq : s^2 = 4) :
      ∃ a : ℝ, ∀ t, a ≤ t → (z (s*t)).1 ∉ K := by
    let y := dilatePath s z
    let q := lift n.n ∘ y
    have hq : actual n.n q := (hz.dilate s).to_actual hc.pos hc.diff
    have hu : level n.n (q 0) = 1 := by
      change level n.n (lift n.n (y 0)) = 1
      rw [lift_level hc.pos]
      simp only [y,dilatePath,mul_zero,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hsq]
      nlinarith [he 0]
    obtain ⟨a,_,ha⟩ := after_exit hl hc far (X:=fun t => (q t).1)
      (P:=fun t => (q t).2) hq hu
    exact ⟨a,fun t ht hk => (not_lt_of_ge ((hR _ hk).trans (le_max_right _ _))) (ha t ht)⟩
  obtain ⟨a,ha⟩ := exit 2 (by norm_num)
  obtain ⟨b,hb'⟩ := exit (-2) (by norm_num)
  constructor
  · filter_upwards [eventually_ge_atTop (2*a)] with t ht
    simpa only [show 2*(t/2) = t by ring] using ha (t/2) (by linarith)
  · filter_upwards [eventually_le_atBot (-2*b)] with t ht
    simpa only [show -2*(-t/2) = t by ring] using hb' (-t/2) (by linarith)

theorem simple_family {S : Set Medium} (hs : SimpleFamily S) : Family S C11 := by
  obtain ⟨B,hB,h⟩ := simple_lip hs
  have lower : ∃ a : ℝ, 0 < a ∧ ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ B := by
    rcases S.eq_empty_or_nonempty with he|he
    · exact ⟨1,zero_lt_one,by simp [he]⟩
    obtain ⟨a,ha,_,hl⟩ := P1S5Prior.uniform_positive hs he
    refine ⟨a,ha,?_⟩
    intro u hu x
    obtain ⟨p,rfl⟩ := P1S5Prior.covers hs hu
    exact ⟨hl p x,(h _ hu).2 x⟩
  obtain ⟨a,ha,hb⟩ := lower
  refine ⟨a,B,5*B,ha,by linarith,hb,?_,?_⟩
  · rintro m ⟨hd,hm,u,hu,ht⟩
    obtain ⟨n,rfl,hn⟩ := simple_limit hs hu ht
    have lip := JetLip.limit hd (fun i => (h _ (hu i)).1) ht
    obtain ⟨C,hc⟩ := first_bounds ha (fun x => (hm x).1) (fun x => (hm x).2)
      (Helmholtz.HourD.exterior n) lip.1
    have coeff : Coefficient n.n (max C B) :=
      ⟨hc.one.trans (le_max_left _ _),lip.1.differentiable one_ne_zero,hc.pos,
       fun x => (hc.upper x).trans (le_max_left _ _),
       fun x => (hc.inv x).trans (le_max_left _ _),
       fun x => (hc.grad x).trans (le_max_left _ _),
       fun x y => (lip.2 x y).trans (mul_le_mul_of_nonneg_right
         (le_max_right _ _) (norm_nonneg _))⟩
    exact simple_nontrapping hn coeff ⟨coeff.one,coeff.pos,coeff.upper,coeff.inv,coeff.grad⟩
  intro u hu
  have hh : Helmholtz.Main.RealC11 B u := by
    refine ⟨fun x => abs_le.mpr ⟨?_,?_⟩,(h u hu).1⟩
    · linarith [u.pos x]
    · linarith [(h u hu).2 x]
  exact hh.full (by linarith)

#print axioms simple_family
end Helmholtz.Main.Block41
end
