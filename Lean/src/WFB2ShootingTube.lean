import Helmholtz.P1S5Closure

/-! Lemma 5.5. Compactness upgrade of local shooting charts. A
chart need only solve locally in velocity. The escape estimate will
give a compact ball containing every other candidate chord. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Set Metric Filter
open scoped Topology ContDiff
variable {A : Type*} [TopologicalSpace A]

abbrev Endpoints (A : Type*) := A × Plane × Plane

def endpointSet (A : Type*) (b : ℝ) : Set (Endpoints A) :=
  univ ×ˢ (closedBall 0 b ×ˢ closedBall 0 b)

def Shot (F : A → Plane → Plane → Plane) (q : Endpoints A) (v : Plane) : Prop :=
  F q.1 q.2.1 v = q.2.2

def RegularShot (F : A → Plane → Plane → Plane) (q : Endpoints A) (v : Plane) : Prop :=
  DifferentiableAt ℝ (F q.1 q.2.1) v ∧ Function.Bijective (fderiv ℝ (F q.1 q.2.1) v)

def UniqueShot (F : A → Plane → Plane → Plane) (q : Endpoints A) : Prop :=
  ∃ v, Shot F q v ∧ RegularShot F q v ∧ ∀ w, Shot F q w → w = v

def LocalShot (F : A → Plane → Plane → Plane) (q : Endpoints A) (v : Plane) : Prop :=
  ∃ V : Set Plane, IsOpen V ∧ v ∈ V ∧ ∀ᶠ p in 𝓝 q,
    ∃ u, Shot F p u ∧ RegularShot F p u ∧ ∀ w ∈ V, Shot F p w → w = u

variable {F : A → Plane → Plane → Plane} {q : Endpoints A} {R b : ℝ}

theorem stable_shot
    (hc : Continuous (fun p : Endpoints A × Plane => F p.1.1 p.1.2.1 p.2))
    (hu : UniqueShot F q) (hl : ∀ v, Shot F q v → LocalShot F q v)
    (hb : ∀ᶠ p in 𝓝 q, ∀ w, Shot F p w → ‖w‖ ≤ R) :
    ∀ᶠ p in 𝓝 q, UniqueShot F p := by
  obtain ⟨v,hv,_,uniq⟩ := hu
  obtain ⟨V,hV,hm,hnear⟩ := hl v hv
  let U := {p : Endpoints A × Plane | ¬ Shot F p.1 p.2}
  have ho : IsOpen U :=
    (isClosed_eq hc continuous_fst.snd.snd).isOpen_compl
  have hK : IsCompact (closedBall (0:Plane) R ∩ Vᶜ) :=
    (isCompact_closedBall _ _).inter_right hV.isClosed_compl
  have hsub : ({q} : Set (Endpoints A)) ×ˢ (closedBall 0 R ∩ Vᶜ) ⊆ U := by
    rintro ⟨p,w⟩ ⟨hp,_,hw⟩
    change p = q at hp
    subst p
    exact fun h => hw (by rw [uniq w h]; exact hm)
  obtain ⟨P,W,hP,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton hK ho hsub
  filter_upwards [hP.mem_nhds (h₁ (mem_singleton q)),hb,hnear] with p hp hbd hsol
  obtain ⟨u,hs,hreg,huniq⟩ := hsol
  refine ⟨u,hs,hreg,?_⟩
  intro w hw
  apply huniq w _ hw
  by_contra hn
  have hh : (p,w) ∈ U := h₃ ⟨hp,h₂ ⟨mem_closedBall_zero_iff.mpr (hbd w hw),hn⟩⟩
  exact hh hw

theorem uniform_enlargement [CompactSpace A] {P : Endpoints A → Prop}
    (h : ∀ q ∈ endpointSet A 1, ∀ᶠ p in 𝓝 q, P p) :
    ∃ b : ℝ, 1 < b ∧ ∀ q ∈ endpointSet A b, P q := by
  let K := endpointSet A 1
  have hk : IsCompact K := isCompact_univ.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let H := fun p : ℝ × Endpoints A =>
    (p.2.1,p.1 • p.2.2.1,p.1 • p.2.2.2)
  have hc : Continuous H := by unfold H; fun_prop
  have hm : ({1} : Set ℝ) ×ˢ K ⊆ H ⁻¹' interior {p | P p} := by
    rintro ⟨t,q⟩ ⟨ht,hq⟩
    change t = 1 at ht
    subst t
    have he : H (1,q) = q := by simp [H]
    rw [mem_preimage,he]
    exact mem_interior_iff_mem_nhds.mpr (h q hq)
  obtain ⟨V,U,hV,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton hk
    (isOpen_interior.preimage hc) hm
  obtain ⟨b,hb,hb'⟩ := (eventually_mem_nhdsWithin.and
    (show ∀ᶠ t in 𝓝[>] (1:ℝ), t ∈ V from
      mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (h₁ (mem_singleton _))))).exists
  have h₀ : 0 < b := zero_lt_one.trans hb
  have shrink (x : Plane) (hx : x ∈ closedBall (0:Plane) b) :
      b⁻¹ • x ∈ closedBall (0:Plane) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h₀),
      inv_mul_le_iff₀ h₀,mul_one]
    exact mem_closedBall_zero_iff.mp hx
  refine ⟨b,hb,?_⟩
  rintro ⟨a,x,y⟩ ⟨_,hx,hy⟩
  let q : Endpoints A := (a,b⁻¹ • x,b⁻¹ • y)
  have hq : q ∈ K := ⟨mem_univ _,shrink x hx,shrink y hy⟩
  have he : H (b,q) = (a,x,y) := by simp [H,q,smul_smul,h₀.ne']
  have hp : H (b,q) ∈ interior {p | P p} := h₃ ⟨hb',h₂ hq⟩
  rw [he] at hp
  exact interior_subset hp

#print axioms stable_shot
#print axioms uniform_enlargement
end Helmholtz.Interfaces.RayForms
end
