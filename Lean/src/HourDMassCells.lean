import HourDShortMass

/-! On cells adjacent to zero momentum the energy condition in
separatedAt already fails. All other cells use the no-loop theorem
away from zero time, with the short-time estimate at zero. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.P1S4Actual
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.P1S4Reference (Approaches)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Paper.SmoothRows (diagMass jointCap joint_bounds all_time diagMass_pos)
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
variable {m : ℝ → Plane → ℝ} {χ «ω» : ℝ → ℝ} {B : Symbol}
    {w f : Fn} {u a b T r R c C₀ d : ℝ} {z : Phase}

def TimeMajorant (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (T : ℝ) (B : Symbol) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (-T) T, ∀ x,
    ‖fieldKernel m B B χ h t x x‖ ≤ C*diagMass h t

theorem zero_cells (rules : Calculus) (M : Motion m) (H : Band χ «ω» a b T)
    (ha : ContDiff ℝ 1 w) (hl : Approaches m w)
    (hu : 0 < u) (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, u ≤ m h x)
    (hsmall : (4*r)^2/u + r < a^2) (hz : ‖z.2‖ ≤ 2*r) (hd : 0 < d) (hdr : d ≤ r)
    (hb : Pure B) (hs : near B z d) : TimeMajorant m χ T B := by
  obtain ⟨Φ,hc,_⟩ := common_actual ha M.smooth M.unique hl M.solves
  let L := rules.leg M.smooth M.unique M.solves hc hb hb H.profile hs hs H.length hd
  obtain ⟨C,hC,hk⟩ := L.raw.pointwise H.length hd 1
  refine ⟨jointCap C T,(joint_bounds hC.le).1,?_⟩
  filter_upwards [hk,hm,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with h hk' hm' hh hu' t ht x
  have hp : 0 < h := hh
  have ht' := abs_le.mpr ht
  have hsep : Interfaces.separatedAt m M.flow (fun _ => P1S4Actual.lift B) (fun _ => P1S4Actual.lift B)
      χ d h t := by
    rintro p q ⟨v,hv,he⟩ _ ⟨E,hE,hclose⟩
    have h₁ := dist_triangle p v z
    have h₂ := hs v (lifted_subset B hv)
    have h₃ : dist p.2 z.2 ≤ 2*d := by
      have h₄ : dist p z ≤ 2*d := by linarith
      rw [Prod.dist_eq] at h₄
      exact le_of_max_le_right h₄
    rw [dist_eq_norm] at h₃
    have h₄ : ‖p.2‖ ≤ 4*r := by linarith [norm_sub_norm_le p.2 z.2]
    have h₅ := div_le_div₀ (sq_nonneg (4*r)) (pow_le_pow_left₀ (norm_nonneg p.2) h₄ 2)
      hu (hm' p.1)
    exfalso
    linarith [(H.bounds (H.cover hE)).1,(abs_lt.mp hclose).1]
  have hg := hk' t ht' hsep (x,x)
  rw [pow_one] at hg
  exact hg.trans (all_time hC.le H.length hp (le_of_lt hu') ht')

theorem cell_radius (rules : Calculus) (M : Motion m) (H : Band χ «ω» a b T)
    (hf : CompleteFlow w) (ha : ContDiff ℝ 1 w) (hl : Approaches m w)
    (hb : Bounds w C₀) (hflat : flatOutside w 2)
    (hc : 0 < c) (hv : ∀ x : Plane, ‖x‖ ≤ 2 → Positive w f c x)
    {K : Set Phase} (hk : IsCompact K) (hx : ∀ z ∈ K, ‖z.1‖ ≤ 2) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ K, ∀ B : Symbol, Pure B → near B z d → TimeMajorant m χ T B := by
  obtain ⟨u,_,hu,_,hm⟩ := M.smooth.1
  have hlr : ∀ᶠ r in 𝓝[>] (0:ℝ), (4*r)^2/u + r < a^2 := by
    have hcont : Continuous (fun r : ℝ => (4*r)^2/u+r) := by fun_prop
    exact hcont.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (show (4*(0:ℝ))^2/u+0 < a^2 by simpa using sq_pos_of_pos H.pos))
  obtain ⟨r,hr,hsmall⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and hlr).exists
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn continuous_snd.continuousOn
  let Z := K ∩ {z : Phase | 2*r ≤ ‖z.2‖}
  have hZ : IsCompact Z := hk.inter_right (isClosed_le continuous_const continuous_snd.norm)
  have hp (z : Phase) (hz : z ∈ Z) : 0 < sampledEnergy w z :=
    div_pos (sq_pos_of_pos (lt_of_lt_of_le (by positivity : 0 < 2*r) hz.2)) (hb.pos z.1)
  obtain ⟨τ,hτ,hshort⟩ := short_mass rules M H.profile hr (by positivity : 0 < |R|+r)
  obtain ⟨s,hs,hmiss⟩ := diagonal_miss hf ha hb hflat hZ (fun z hz => hx z hz.1) hp hc hv hτ T
  let d := min (r/2) (s/3)
  have hd : 0 < d := by unfold d; positivity
  have hdr : d ≤ r/2 := min_le_left _ _
  have hds : d ≤ s/3 := min_le_right _ _
  refine ⟨d,hd,?_⟩
  intro z hz B hB hloc
  rcases le_total ‖z.2‖ (2*r) with hlow|hhigh
  · exact zero_cells rules M H ha hl hu (hm.mono fun _ h x => (h.2 x).1)
      hsmall hlow hd (by linarith) hB hloc
  have hvel (x ξ : Plane) (hne : B x ξ ≠ 0) : ‖ξ‖ ∈ Icc r (|R|+r) := by
    have h₁ := hloc (x,ξ) (subset_tsupport _ hne)
    rw [Prod.dist_eq] at h₁
    have h₂ : dist ξ z.2 ≤ d := le_of_max_le_right h₁
    have h₃ := h₂
    rw [dist_comm,dist_eq_norm] at h₃
    rw [dist_eq_norm] at h₂
    have hbound : ‖z.2‖ ≤ R := hR z hz
    constructor
    · linarith [norm_sub_norm_le z.2 ξ]
    linarith [norm_sub_norm_le ξ z.2,le_abs_self R]
  obtain ⟨C,hC,hc'⟩ := hshort B hB hvel
  obtain ⟨D,hD,hd'⟩ := field_miss rules M.smooth M.unique M.solves ha hl H.length hd
    (show 3*d ≤ s by linarith) (show 4*d ≤ ‖z.2‖ by linarith) hB hloc H.profile 1
  have hsub : tsupport (Function.uncurry B) ⊆ Metric.closedBall z s :=
    fun y hy => Metric.mem_closedBall.mpr ((hloc y hy).trans (by linarith))
  have hJ := (joint_bounds (T:=T) hD.le).1
  refine ⟨C+jointCap D T,by positivity,?_⟩
  filter_upwards [hc',hd',self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with h hs' hl' hh hu' t ht x
  have hh' : 0 < h := hh
  have ht' := abs_le.mpr ht
  have hdiag := diagMass_pos hh' t
  rw [add_mul]
  rcases le_total |t| τ with hu|hu
  · exact (hs' t hu x).trans (le_add_of_nonneg_right (by positivity))
  have hm' := hmiss z ⟨hz,hhigh⟩ t hu ht' _ _ hsub hsub
  have he := hl' t ht hm' x x
  rw [pow_one] at he
  exact (he.trans (all_time hD.le H.length hh' (le_of_lt hu') ht')).trans
    (le_add_of_nonneg_left (by positivity))

#print axioms cell_radius
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
