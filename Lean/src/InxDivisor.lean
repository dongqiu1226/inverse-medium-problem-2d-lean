import InxFiltration

/-!
Paper 2351–2357. Division on the vertical momentum cutoff. A chart
is closed under multiplication by arbitrary smooth real functions of
η. Its mixed derivatives obey the elementary affine product rule.
The reciprocal below is constructed on the actual separated region.
-/
noncomputable section
open Set
open scoped ContDiff

namespace Helmholtz.Instability.OffAxis
variable {S I : Type*} [AddCommGroup S] [Module ℝ S] {p : Jets S I}

def cutRegion (c : ℝ) := {η : ℝ | c/2 ≤ |η|}

def Matches (p : Jets S I) (f : ℝ → ℝ) (u v : S) : Prop :=
  ∀ i : I, p.tier i = 0 → p.value i 0 v = (f (p.eta i) : ℂ) * p.value i 0 u

/-- The tier-zero coordinates evaluate the symbol at all points.
Higher tiers encode derivatives in the other phase variables. -/
structure Chart (p : Jets S I) (c R : ℝ) : Prop where
  lower : ∀ i : I, c/2 ≤ |p.eta i|
  upper : ∀ i : I, |p.eta i| ≤ R
  ext : ∀ u v : S, (∀ i : I, p.tier i=0 → p.value i 0 u = p.value i 0 v) → u=v
  smooth_mul : ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (cutRegion c) → ∀ u : S, ∃ v, Matches p f u v
  affine : ∀ b e : ℝ, ∀ u v : S, Matches p (fun η ↦ b*η+e) u v →
    ∀ (i : I) (j : ℕ), p.value i j v =
      ((b*p.eta i+e:ℝ):ℂ) * p.value i j u +
      ((b*(j:ℝ):ℝ):ℂ) * p.value i (j-1) u

variable {c R : ℝ}

def scalarAction (hp : Chart p c R) (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (cutRegion c))
    (u : S) := Classical.choose (hp.smooth_mul f hf u)

theorem action_matches (hp : Chart p c R) (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (cutRegion c))
    (u : S) : Matches p f u (scalarAction hp f hf u) :=
  Classical.choose_spec (hp.smooth_mul f hf u)

theorem scalar_add (hp : Chart p c R) (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (cutRegion c))
    (u v : S) :
    scalarAction hp f hf (u+v) = scalarAction hp f hf u + scalarAction hp f hf v := by
  refine hp.ext _ _ ?_
  intro i hi
  rw [action_matches hp f hf _ i hi,map_add,map_add,
    action_matches hp f hf _ i hi,action_matches hp f hf _ i hi,mul_add]

def SafeAt (a : ℤ) (c : ℝ) (N : ℕ) (k : ℝ) : Prop :=
  ∀ η ∈ cutRegion c, c/2 ≤ |divisor a η N k|

open scoped Classical in
def safeDivisor (a : ℤ) (c : ℝ) (N : ℕ) (k η : ℝ) :=
  if SafeAt a c N k then divisor a η N k else 1

theorem safe_smooth (a : ℤ) (c : ℝ) (N : ℕ) (k : ℝ) :
    ContDiffOn ℝ ∞ (safeDivisor a c N k) (cutRegion c) := by
  classical
  unfold safeDivisor
  by_cases h : SafeAt a c N k
  · simp only [if_pos h,divisor]
    fun_prop
  · simp only [if_neg h]
    exact contDiffOn_const

theorem safe_nonzero (a : ℤ) (hc : 0 < c) (N : ℕ) (k : ℝ) {η : ℝ}
    (hη : η ∈ cutRegion c) : safeDivisor a c N k η ≠ 0 := by
  classical
  unfold safeDivisor
  split_ifs with h
  · exact abs_pos.mp ((half_pos hc).trans_le (h η hη))
  · exact one_ne_zero

def lead (hp : Chart p c R) (a : ℤ) : Family S →+ Family S where
  toFun u N k := scalarAction hp _ (safe_smooth a c N k) (u N k)
  map_zero' := by
    funext N k
    apply hp.ext
    intro i hi
    rw [action_matches hp _ (safe_smooth a c N k) _ i hi]
    simp
  map_add' u v := by
    funext N k
    exact scalar_add hp _ (safe_smooth a c N k) (u N k) (v N k)

def quotient (hp : Chart p c R) (hc : 0 < c) (a : ℤ) (u : Family S) : Family S :=
  fun N k ↦ scalarAction hp (fun η ↦ (safeDivisor a c N k η)⁻¹)
    ((safe_smooth a c N k).inv (fun _ hη ↦ safe_nonzero a hc N k hη)) (u N k)

theorem exact_division (hp : Chart p c R) (hc : 0 < c) (a : ℤ) (u : Family S) :
    lead hp a (quotient hp hc a u) = u := by
  funext N k
  refine hp.ext _ _ ?_
  intro i hi
  change p.value i 0 (scalarAction hp _ (safe_smooth a c N k) _) = _
  rw [action_matches hp _ (safe_smooth a c N k) _ i hi]
  unfold quotient
  rw [action_matches hp _ _ _ i hi,Complex.ofReal_inv,← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (safe_nonzero a hc N k (hp.lower i))),one_mul]

def largeAt (a : ℤ) (c : ℝ) := ⌈2*|(a:ℝ)|/c⌉₊

theorem safe_band {a : ℤ} (ha : a ≠ 0) (hc : 0 < c) {J N : ℕ} (hJ : 0 < J)
    (hN : 1 ≤ N) (hl : largeAt a c ≤ N) {k : ℝ} (hk : Band J N k) :
    SafeAt a c N k := by
  intro η hη
  have h : 2*|(a:ℝ)|/c ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.mpr hl)
  exact divisor_floor hN hk hJ ha hc hη
    (by simpa [mul_comm] using (div_le_iff₀ hc).mp h)

theorem jet_rule (hp : Chart p c R) (a : ℤ) {N : ℕ} {k : ℝ}
    (h : SafeAt a c N k) (u : Family S) (i : I) (j : ℕ) :
    p.value i j ((lead hp a u) N k) =
      (divisor a (p.eta i) N k : ℂ) * p.value i j (u N k) +
      ((2*(a:ℝ)*j:ℝ):ℂ) * p.value i (j-1) (u N k) := by
  classical
  have he : Matches p (fun η ↦ 2*(a:ℝ)*η+(a:ℝ)^2*shift N k)
      (u N k) ((lead hp a u) N k) := by
    intro i hi
    change p.value i 0 (scalarAction hp _ (safe_smooth a c N k) _) = _
    rw [action_matches hp _ _ _ i hi,safeDivisor,if_pos h]
    rfl
  exact hp.affine _ _ _ _ he i j

#print axioms action_matches
#print axioms scalar_add
#print axioms safe_smooth
#print axioms safe_nonzero
#print axioms exact_division
#print axioms safe_band
#print axioms jet_rule

end Helmholtz.Instability.OffAxis
end
