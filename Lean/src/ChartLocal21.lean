import ChartTransfer

/-! Passage from spatial pseudolocality to the actual multiplication
cutoff. The base projection may be empty. No choice of inverse on
the complement of the patch is involved in the tail estimate. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {Ψ : MicrolocalClass (Waves ν)}
set_option maxHeartbeats 1800000

/-- Off-diagonal L² estimate for any input with a fixed spatial gap.
Only the forward chart appears here. -/
def SpatialTail (f : ℂ → Triple) (k : ℕ → ℝ) (Ψ : MicrolocalClass (Waves ν)) :=
  ∀ Q, Ψ.admissible Q → ∀ ρ : ℝ, 0 < ρ → ∀ j : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ v : Waves ν,
      (∀ᵐ y ∂ν, y ∈ f '' Metric.cthickening ρ (Prod.fst '' Ψ.support Q) → v y = 0) →
        ‖Q n v‖ ≤ C * scale k n ^ j * ‖v‖

theorem Transfer.spatial_gap (p : Transfer ν M a D f) {K : Set ℂ} (hc : IsCompact K)
    (hK : K ⊆ D) {φ : C(ℂ,ℝ)} (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, φ z = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n (v : Waves ν), ∀ᵐ y ∂ν,
      y ∈ f '' Metric.cthickening ρ K →
        (v - baseCut p φ n v : Waves ν) y = 0 := by
  have hsub : K ⊆ D ∩ _root_.interior {z | φ z = 1} :=
    fun x hx => ⟨hK hx,mem_interior_iff_mem_nhds.mpr (h x hx)⟩
  obtain ⟨ρ,hρ,hU⟩ := hc.exists_cthickening_subset_open
    (p.round.region.inter isOpen_interior) hsub
  refine ⟨ρ,hρ,?_⟩
  intro n v
  filter_upwards [p.baseCut_ae φ n v,Lp.coeFn_sub v (baseCut p φ n v)] with y hy he hm
  obtain ⟨z,hz,rfl⟩ := hm
  have hz' := (hU hz).1
  have hone : φ z = 1 := (show z ∈ {w | φ w = 1} from interior_subset (hU hz).2)
  let x : Disk := ⟨z,Metric.closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 4) (p.small hz')⟩
  have hx : x ∈ patch D := hz'
  have eq : coordinates (p.inv (f z)) = z := by
    change coordinates (p.inv (place f x)) = z
    rw [p.cancel x hx]
    rfl
  rw [he,Pi.sub_apply,hy,indicator_of_mem (show f z ∈ f '' D from ⟨z,hz',rfl⟩),eq,hone]
  simp

theorem right_cut_from_gap (p : Transfer ν M a D f) (hk : ∀ n, 1 ≤ k n)
    (sym : ChartSymbols M D k Ψ) (conf : ∀ Q, Ψ.admissible Q → Ψ.support Q ⊆ phaseOpen M D)
    (tail : SpatialTail f k Ψ) : RightCut p k Ψ := by
  intro Q hQ φ _ _ _ hone j
  have hd : Prod.fst '' Ψ.support Q ⊆ D := by
    rintro _ ⟨x,hx,rfl⟩
    exact (conf Q hQ hx).1
  obtain ⟨ρ,hρ,gap⟩ := p.spatial_gap ((sym.compact Q hQ).image continuous_fst)
    hd (φ:=φ) (by rintro _ ⟨x,hx,rfl⟩; exact hone x hx)
  obtain ⟨C,hC,h⟩ := tail Q hQ ρ hρ j
  let V := ContinuousLinearMap.id ℂ (Waves ν) - baseCut p φ 0
  refine ⟨C * ‖V‖,?_⟩
  filter_upwards [h] with n hn
  have hs : 0 < scale k n := inv_pos.mpr (zero_lt_one.trans_le (hk n))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖Q n (V v)‖ ≤ _
  exact (hn (V v) (gap n v)).trans ((mul_le_mul_of_nonneg_left (V.le_opNorm v)
    (show 0 ≤ C * scale k n ^ j by positivity)).trans_eq (by ring))

#print axioms right_cut_from_gap
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
