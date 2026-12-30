import Upq.TraceSign

/-! # Orthogonal decomposition of the two-factor trace form -/

noncomputable section
open Finset
namespace Upq.Datum
open Upq.Compact TensorPair
variable (D : Datum)

def project (μ : D.Weight) : Module.End ℂ D.ArraySpace :=
  ((D.resolution.proj μ).compLeft _).compLeft _

theorem project_apply (μ : D.Weight) (x : D.ArraySpace) (i j) :
    D.project μ x i j = D.resolution.proj μ (x i j) := rfl

theorem projected_mem (μ : D.Weight) (x : D.ArraySpace) (i j) :
    D.project μ x i j ∈ D.G.space D.X μ := by
  rw [D.space_eq]
  exact D.resolution.mem _ _

theorem project_component (μ : D.Weight) {δ : D.Weight} {x : D.ArraySpace}
    (hx : x ∈ D.tensorHighest δ) : D.project μ x ∈ D.component δ μ :=
  ⟨(D.resolution.equivariant μ).coupled_map.map_highest hx, D.projected_mem μ x⟩

theorem project_orthogonal {μ ν : D.Weight} (hne : μ ≠ ν) (x y : D.ArraySpace) :
    D.tensorForm (D.project μ x) (D.project ν y) = 0 := by
  simp only [tensorForm, traceForm, Sesqui.diagonal_apply]
  exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ D.isotype_orthogonal hne
    (D.resolution.mem μ (x i j)) (D.resolution.mem ν (y i j))

theorem project_fixed {μ δ : D.Weight} {v : D.ArraySpace} (hv : v ∈ D.component δ μ) :
    D.project μ v = v := by
  ext i j
  exact D.resolution.fixed μ _ ((D.space_eq μ).le (hv.2 i j))

theorem project_other {μ ν δ : D.Weight} (hne : μ ≠ ν)
    {v : D.ArraySpace} (hv : v ∈ D.component δ ν) : D.project μ v = 0 := by
  ext i j
  exact D.resolution.other μ ν hne _ ((D.space_eq ν).le (hv.2 i j))

theorem project_expansion (x : D.ArraySpace) :
    ∃ t : Finset D.Weight, ∀ s : Finset D.Weight, t ⊆ s → ∑ μ ∈ s, D.project μ x = x := by
  classical
  choose t ht using fun ij : Index D.p D.q × Index D.p D.q ↦ D.resolution.expansion (x ij.1 ij.2)
  refine ⟨univ.biUnion t,fun s hs ↦ ?_⟩
  ext i j
  simp only [Finset.sum_apply, project_apply]
  exact ht (i,j) s (fun μ hμ ↦ hs (mem_biUnion.mpr ⟨(i,j),mem_univ _,hμ⟩))

/-- Only finitely many summands contribute to a given pair of vectors. -/
theorem pairing_expansion (x y : D.ArraySpace) :
    ∃ s : Finset D.Weight, D.τ ∈ s ∧ D.tensorForm x y =
      ∑ μ ∈ s, D.tensorForm (D.project μ x) (D.project μ y) := by
  classical
  obtain ⟨s,hs⟩ := D.project_expansion x
  obtain ⟨t,ht⟩ := D.project_expansion y
  let F := insert D.τ (s ∪ t)
  have hx := hs F (Subset.trans subset_union_left (subset_insert _ _))
  have hy := ht F (Subset.trans subset_union_right (subset_insert _ _))
  refine ⟨F,mem_insert_self _ _,?_⟩
  conv_lhs => rw [← hx, ← hy]
  rw [map_sum D.tensorForm, LinearMap.sum_apply]
  apply sum_congr rfl
  intro μ hμ
  rw [map_sum]
  exact sum_eq_single_of_mem μ hμ fun ν _ hne ↦ D.project_orthogonal hne.symm x y

theorem single_pairing {x y : D.ArraySpace}
    (hs : ∀ μ : D.Weight, D.project μ x ≠ 0 → D.project μ y ≠ 0 → μ = D.τ) :
    D.tensorForm x y = D.tensorForm (D.project D.τ x) (D.project D.τ y) := by
  classical
  obtain ⟨s,hτ,he⟩ := D.pairing_expansion x y
  rw [he]
  refine sum_eq_single_of_mem _ hτ (fun μ _ hne ↦ ?_)
  by_cases hx : D.project μ x = 0
  · simp [hx]
  have hy : D.project μ y = 0 := by_contra (fun hy ↦ hne (hs μ hx hy))
  simp [hy]

theorem pairing_via_line {δ : D.Weight} {v x y : D.ArraySpace}
    (hv : v ∈ D.component δ D.τ) (hn : D.tensorForm v v = 1)
    (hl : Module.finrank ℂ (D.component δ D.τ) = 1) (hx : x ∈ D.tensorHighest δ)
    (hs : ∀ μ : D.Weight, D.project μ x ≠ 0 → D.project μ y ≠ 0 → μ = D.τ) :
    D.tensorForm x y = D.tensorForm x v * D.tensorForm v y := by
  have hv0 : v ≠ 0 := by intro he; simp [he] at hn
  let z : D.component δ D.τ := ⟨v,hv⟩
  have hz : z ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp hl
    ⟨D.project D.τ x,D.project_component _ hx⟩
  have he : D.project D.τ x = c • v := congrArg Subtype.val hc.symm
  have h₁ : D.tensorForm x v = D.tensorForm (D.project D.τ x) v :=
    (D.single_pairing (x := x) (y := v) (fun _ _ h ↦
      by_contra (fun hne ↦ h (D.project_other hne hv)))).trans (by rw [D.project_fixed hv])
  have h₂ : D.tensorForm v y = D.tensorForm v (D.project D.τ y) :=
    (D.single_pairing (x := v) (y := y) (fun _ h _ ↦
      by_contra (fun hne ↦ h (D.project_other hne hv)))).trans (by rw [D.project_fixed hv])
  rw [D.single_pairing hs,h₁,h₂,he]
  simp [hn]

theorem nonnegative_support {x : D.ArraySpace}
    (h : ∀ μ : D.Weight, D.project μ x ≠ 0 → D.G.NonnegativeAt D.X D.H μ) :
    0 ≤ (D.tensorForm x x).re := by
  obtain ⟨s,_,he⟩ := D.pairing_expansion x x
  rw [he, Complex.re_sum]
  apply sum_nonneg
  intro μ _
  by_cases hx : D.project μ x = 0
  · simp [hx]
  simp only [tensorForm, traceForm, Sesqui.diagonal_apply, Complex.re_sum]
  exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ h μ hx _ (D.projected_mem μ x i j)

theorem projected_occurs {x : D.ArraySpace} {μ : D.Weight} (hx : D.project μ x ≠ 0) :
    D.G.Occurs D.X μ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  exact D.occurs_of_isotype (μ := μ) (D.resolution.mem μ (x i j)) hj

end Upq.Datum
