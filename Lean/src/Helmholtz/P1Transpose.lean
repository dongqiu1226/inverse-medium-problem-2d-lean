import Helmholtz.Scattering

/-! Lemma 4.7, lines 1122–1149, C. The transpose on complex L² spaces
uses the bilinear pairing. Its norm and its Hilbert–Schmidt mass are
preserved. In particular the two conjugations cannot be omitted in the
measured field identity. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Helmholtz.Scattering
open scoped InnerProduct
namespace Helmholtz.P1Transpose

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem star_norm (v : Lp ℂ 2 μ) : ‖star v‖ = ‖v‖ := by
  have h : ∀ᵐ x ∂μ, ‖(star v) x‖ = ‖v x‖ := by
    filter_upwards [Lp.coeFn_star v] with x hx
    simp [hx]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ h' => h'.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ h' => h'.ge))

theorem star_pair (u v : Lp ℂ 2 μ) :
    inner ℂ (star u) v = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star u] with x hx
  simp [hx,RCLike.inner_apply,mul_comm]

theorem pair_swap (u v : Lp ℂ 2 μ) :
    inner ℂ (star u) v = inner ℂ (star v) u := by
  simp only [star_pair,mul_comm]

private theorem star_add_lp (u v : Lp ℂ 2 μ) : star (u+v) = star u + star v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (u+v),Lp.coeFn_add u v,
    Lp.coeFn_add (star u) (star v),Lp.coeFn_star u,Lp.coeFn_star v] with x h k l m n
  rw [h,l]
  change star ((u+v) x) = (star u) x + (star v) x
  rw [k,m,n]
  simp

private theorem star_smul_lp (c : ℂ) (u : Lp ℂ 2 μ) :
    star (c • u) = star c • star u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (c • u),Lp.coeFn_smul c u,
    Lp.coeFn_smul (star c) (star u),Lp.coeFn_star u] with x h k l m
  rw [h,l]
  change star ((c • u) x) = star c • (star u) x
  rw [k,m]
  simp

def transpose (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := fun u => star ((A†) (star u))
       map_add' := by intros; rw [star_add_lp,map_add,star_add_lp]
       map_smul' := by intros; simp only [star_smul_lp,map_smul,star_star,RingHom.id_apply] } :
      Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ) ‖A‖
    (by
      intro u
      change ‖star ((A†) (star u))‖ ≤ ‖A‖ * ‖u‖
      rw [star_norm]
      simpa only [LinearIsometryEquiv.norm_map,star_norm] using
        (A†).le_opNorm (star u))

theorem transpose_pair (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (u : Lp ℂ 2 ν) (v : Lp ℂ 2 μ) :
    (∫ x, transpose A u x * v x ∂μ) = ∫ y, u y * A v y ∂ν := by
  rw [← star_pair, ← star_pair]
  change inner ℂ (star (star ((A†) (star u)))) v = _
  rw [star_star,adjoint_inner_left]

theorem transpose_norm (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) :
    ‖transpose A‖ = ‖A‖ := by
  refine le_antisymm ((transpose A).opNorm_le_bound (norm_nonneg _) ?_) ?_
  · intro u
    change ‖star ((A†) (star u))‖ ≤ ‖A‖ * ‖u‖
    rw [star_norm]
    simpa only [LinearIsometryEquiv.norm_map,star_norm] using (A†).le_opNorm (star u)
  · suffices h : ‖A†‖ ≤ ‖transpose A‖ by simpa only [LinearIsometryEquiv.norm_map] using h
    refine (A†).opNorm_le_bound (norm_nonneg _) ?_
    intro u
    have h := (transpose A).le_opNorm (star u)
    change ‖star ((A†) (star (star u)))‖ ≤ ‖transpose A‖ * ‖star u‖ at h
    rwa [star_star,star_norm,star_norm] at h

theorem star_sum {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (u : Lp ℂ 2 μ) :
    HasSum (fun i => ‖inner ℂ (star (b i)) u‖ ^ 2) (‖u‖ ^ 2) := by
  have h := hilbert_parseval b (star u)
  rw [star_norm] at h
  simp_rw [pair_swap (b _) u,norm_inner_symm (𝕜 := ℂ) (star u)]
  exact h

theorem transpose_mass {ι κ : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (c : HilbertBasis κ ℂ (Lp ℂ 2 ν))
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {E : ℝ} (h : HasSum (fun i => ‖A (b i)‖ ^ 2) E) :
    HasSum (fun j => ‖transpose A (c j)‖ ^ 2) E := by
  let F := fun p : ι × κ => ‖inner ℂ (star (c p.2)) (A (b p.1))‖ ^ 2
  have hr (i : ι) : HasSum (fun j => F (i,j)) (‖A (b i)‖ ^ 2) :=
    star_sum c (A (b i))
  have hs : Summable F := by
    refine (summable_prod_of_nonneg (f := F) (fun p => sq_nonneg _)).mpr
      ⟨fun i => (hr i).summable, ?_⟩
    have e : (fun i => ∑' j, F (i, j)) = fun i => ‖A (b i)‖ ^ 2 :=
      funext fun i => (hr i).tsum_eq
    rw [e]
    exact h.summable
  have he : (∑' p, F p) = E := by
    rw [hs.tsum_prod]
    exact (tsum_congr fun i => (hr i).tsum_eq).trans h.tsum_eq
  have hf : HasSum F E := he ▸ hs.hasSum
  have ht : HasSum (fun p : κ × ι => F p.swap) E :=
    (Equiv.prodComm κ ι).hasSum_iff.mpr hf
  refine ht.prod_fiberwise ?_
  intro j
  change HasSum (fun i => ‖inner ℂ (star (c j)) (A (b i))‖ ^ 2)
    (‖transpose A (c j)‖ ^ 2)
  have hc (i : ι) : inner ℂ (star (c j)) (A (b i)) =
      inner ℂ (star (b i)) (transpose A (c j)) := by
    rw [pair_swap (b i),star_pair,star_pair,transpose_pair]
  simp_rw [hc]
  exact star_sum b (transpose A (c j))

#print axioms star_sum
#print axioms transpose_mass
#print axioms star_norm
#print axioms star_pair
#print axioms pair_swap
#print axioms transpose_pair
#print axioms transpose_norm
end Helmholtz.P1Transpose
end
