import NextB

/-! Section 5, 2118–2135. The two replacements are made successively
in the physical pattern space. The input linear term is still a
separate Fourier estimate, and the field realization and cutoff
resolvent estimates are obligations on the direct problem. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Helmholtz.Data MeasureTheory Filter

abbrev FieldSpace (s : Set Plane) :=
  Lp ℂ 2 (volume.restrict (angles ×ˢ s))

/-- The two columns live on the same support. The angular variables
of the columns need not coincide. The L² bound on the map T includes
the contrast, the scattering normalization and the k^(3/2) factor. -/
structure BornFields (F : Forward) (u v : Medium) (m j a C k N : ℝ) where
  s : Set Plane
  T : FieldSpace s →L[ℂ] FieldSpace s →L[ℂ] Pattern
  x : FieldSpace s
  y : FieldSpace s
  x₀ : FieldSpace s
  y₀ : FieldSpace s
  M : ℝ
  pos : 0 ≤ M
  budget : 3*M^3 ≤ C
  identity : F u k - F v k = T x y
  interaction : ‖T‖ ≤ M*a*k^((3:ℝ)/2)*N^(-m)
  left_incident : ‖x₀‖ ≤ M*N^(-j)
  right_incident : ‖y₀‖ ≤ M*N^(-j)
  cut_left : ‖x-x₀‖ ≤ M*a*k*N^(-m-j)
  cut_right : ‖y-y₀‖ ≤ M*a*k*N^(-m-j)
  incident_fourier : ‖T x₀ y₀‖ ≤ C*a*(k*N^(-(m+j)-1/2))

variable {F : Forward} {u v : Medium} {m j a C k N K : ℝ}

theorem low_field_small (hm : 5 ≤ m) (hj : j ≤ 1)
    (hn : 1 ≤ N) (hk : k ≤ K) (hl : K ≤ N^((m+j+1)/2)) :
    k*N^(-m) ≤ 1 := by
  have h := hk.trans (hl.trans
    (Real.rpow_le_rpow_of_exponent_le hn (show (m+j+1)/2 ≤ m by linarith)))
  have hn' := zero_lt_one.trans_le hn
  rw [Real.rpow_neg hn'.le,←div_eq_mul_inv]
  exact (div_le_one (Real.rpow_pos_of_pos hn' m)).mpr h

theorem born_pair_remainder (hm : 5 ≤ m) (hj : j ≤ 1)
    (ha : 0 < a) (ha' : a ≤ 1) (hn : 1 ≤ N) (hk : 0 < k)
    (hkK : k ≤ K) (hl : K ≤ N^((m+j+1)/2))
    (d : BornFields F u v m j a C k N) :
    ‖F u k - F v k - d.T d.x₀ d.y₀‖ ≤
      C*a^2*(k^((5:ℝ)/2)*N^(-2*m-2*j)) := by
  have hM := d.pos
  have hn' := zero_lt_one.trans_le hn
  have hsmall : a * (k*N^(-m)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (low_field_small hm hj hn hkK hl) ha.le).trans
      (by simpa using ha')
  have hcost : d.M*a*k*N^(-m-j) ≤ d.M*N^(-j) := by
    rw [sub_eq_add_neg,Real.rpow_add hn']
    calc
      _ = d.M*N^(-j) * (a*(k*N^(-m))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
  have hy : ‖d.y‖ ≤ 2*(d.M*N^(-j)) := by
    have h := (norm_add_le (d.y-d.y₀) d.y₀).trans
      (add_le_add (d.cut_right.trans hcost) d.right_incident)
    rwa [sub_add_cancel,←two_mul] at h
  have hb (x y : FieldSpace d.s) {U V : ℝ} (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ V) :
      ‖d.T x y‖ ≤ d.M*a*k^((3:ℝ)/2)*N^(-m)*U*V := by
    have hu := (norm_nonneg _).trans hx
    have h₁ := (d.T.le_opNorm x).trans
      (mul_le_mul d.interaction hx (norm_nonneg _) (by positivity))
    exact ((d.T x).le_opNorm y).trans
      (mul_le_mul h₁ hy (norm_nonneg _) (by positivity))
  have he : F u k - F v k - d.T d.x₀ d.y₀ =
      d.T (d.x-d.x₀) d.y + d.T d.x₀ (d.y-d.y₀) := by
    rw [d.identity,map_sub,ContinuousLinearMap.sub_apply, map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    (hb _ _ d.cut_left hy) (hb _ _ d.left_incident d.cut_right)).trans ?_)
  have hpow : k^((5:ℝ)/2) = k^((3:ℝ)/2)*k := by
    rw [←Real.rpow_add_one hk.ne']; norm_num
  have hN : N^(-2*m-2*j) = N^(-m)*N^(-m-j)*N^(-j) := by
    rw [←Real.rpow_add hn',←Real.rpow_add hn']
    congr 1
    ring
  refine le_trans (b := (3*d.M^3)*a^2*(k^((5:ℝ)/2)*N^(-2*m-2*j))) ?_
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right d.budget (sq_nonneg _)) (by positivity))
  rw [hpow,hN]
  exact le_of_eq (by ring)

def FieldAndChord (F : Forward) (S : Set Medium) (f : Plane → ℝ)
    (B m j a C K N : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u.n = signed f N a m → v.n = signed f N (-a) m →
    ∀ k ∈ Helmholtz.Data.band K,
      (K ≤ N^((m+j+1)/2) → Nonempty (BornFields F u v m j a C k N)) ∧
      (N^((m+j+1)/2) < K → Nonempty (ChordProfile B N m j a C f u v))

theorem pair_from_fields {B : ℝ} {f : Plane → ℝ} {S : Set Medium}
    (hm : 5 ≤ m) (hj : j ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hK : 2 ≤ K) (hn : 1 ≤ N)
    (h : FieldAndChord F S f B m j a C K N) :
    ResponseAndChords F S f B m j a C K N := by
  intro p hp q hq hp' hq' w hw
  obtain ⟨lo,hi⟩ := h p hp q hq hp' hq' w hw
  refine ⟨?_,hi⟩
  intro hl
  obtain ⟨d⟩ := lo hl
  have hpos : 0 < w := by linarith [show K/2 ≤ w from hw.1]
  exact ⟨_, d.incident_fourier,born_pair_remainder hm hj ha ha' hn hpos hw.2 hl d⟩

def FieldFamilies (B C : ℝ) (F : Forward) (l : ℕ) (β ε : ℝ) : Prop :=
  let m := (l:ℝ)+β
  let S := smallClass l β ε
  ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
    ∃ X : ℝ, ∀ᶠ K : ℝ in atTop, ∀ N : ℝ, X ≤ N → N ≤ K/8 →
      FieldAndChord F S (oscillatory N) B m 0 a C K N ∧
      FieldAndChord F S (localized N) B m 1 a C K N

theorem responses_of_fields {B β ε : ℝ} {l : ℕ}
    (hm : 5 ≤ (l:ℝ)+β) (h : FieldFamilies B C F l β ε) :
    ResponseFamilies B C F l β ε := by
  obtain ⟨b,hb,H⟩ := h
  refine ⟨min 1 b,lt_min zero_lt_one hb,?_⟩
  intro t ht ht'
  obtain ⟨hu,hb'⟩ := le_min_iff.mp ht'
  obtain ⟨X,hX⟩ := H t ht hb'
  refine ⟨max 1 X,?_⟩
  filter_upwards [hX,eventually_ge_atTop (2:ℝ)] with L hpair hL
  intro n hn hupper
  obtain ⟨hl,hx⟩ := max_le_iff.mp hn
  obtain ⟨h0,h1⟩ := hpair n hx hupper
  exact ⟨pair_from_fields hm zero_le_one ht hu hL hl h0,
    pair_from_fields hm le_rfl ht hu hL hl h1⟩

end Helmholtz.P1S5Flow.Perturb
end
