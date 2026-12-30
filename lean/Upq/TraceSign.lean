import Upq.DoublePieri

/-! # Passage between isotypic forms and the two-factor trace form -/

noncomputable section
open ClassicalFPP Finset
namespace Upq

theorem Sesqui.normalize {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : Sesqui V) (hH : H.IsSymm) (W : Submodule ℂ V)
    {x : V} (hx : x ∈ W) (hp : 0 < (H x x).re) : ∃ v ∈ W, H v v = 1 := by
  let r := (H x x).re
  have hr : 0 < r := hp
  have he : H x x = (r : ℂ) := (Complex.conj_eq_iff_re.mp (hH.eq x x)).symm
  let a : ℂ := (Real.sqrt r : ℂ)
  have ha : a^2 = r := by dsimp only [a]; exact_mod_cast Real.sq_sqrt hr.le
  have ha₀ : a ≠ 0 := by dsimp only [a]; exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have hstar : starRingEnd ℂ a = a := Complex.conj_ofReal _
  refine ⟨a⁻¹ • x,W.smul_mem _ hx,?_⟩
  rw [map_smulₛₗ H, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    map_inv₀, hstar, he, ← ha]
  field_simp

namespace Datum
open Upq.Compact TensorPair
variable (D : Datum)

theorem tensor_symm : D.tensorForm.IsSymm := trace_symm D.H.toForm D.H.hermitian

theorem tensor_sign {S : Submodule ℂ D.X.V} (ε : ℝ)
    (h : ∀ x ∈ S, x ≠ 0 → 0 < ε * (D.H.toForm x x).re)
    (w : D.ArraySpace) (hw : ∀ i j, w i j ∈ S) (hn : w ≠ 0) :
    0 < ε * (D.tensorForm w w).re := by
  have h₀ (i j) : 0 ≤ ε * (D.H.toForm (w i j) (w i j)).re := by
    by_cases hij : w i j = 0
    · simp [hij]
    · exact (h _ (hw i j) hij).le
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  simp only [tensorForm, traceForm, Sesqui.diagonal_apply, Complex.re_sum, mul_sum]
  exact sum_pos' (fun a _ ↦ sum_nonneg fun b _ ↦ h₀ a b)
    ⟨i, mem_univ _,sum_pos' (fun b _ ↦ h₀ i b) ⟨j,mem_univ _,h _ (hw i j) hj⟩⟩

theorem component_nonzero {μ δ : D.Weight} {i j : Index D.p D.q}
    (he : δ.val = transfer μ.val j i) (hne : i ≠ j)
    {S : Submodule ℂ D.X.V} (hs : Pure D.unitAction μ S) (hS : S ≠ ⊥) :
    ∃ v ∈ contribution D.unitAction δ S, v ≠ 0 := by
  obtain ⟨x,hx,hh,h0⟩ := D.resolution.highest_in μ S hs.1 hs.2 hS
  let u : weightSpace D.unitAction μ S := ⟨x,hh,hx⟩
  obtain ⟨L⟩ := contribution_equiv D.rational hs he hne
  refine ⟨(L u).val,(L u).property,?_⟩
  intro h
  exact (L.map_ne_zero_iff.mpr (show u ≠ 0 from fun eq ↦ h0 (congrArg Subtype.val eq)))
    (Subtype.ext h)

theorem unit_vector {δ : D.Weight} {i j : Index D.p D.q}
    (he : δ.val = transfer D.τ.val j i) (hne : i ≠ j) :
    ∃ v ∈ D.component δ D.τ, D.tensorForm v v = 1 := by
  have hs : D.G.space D.X D.τ ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr (D.G.exists_vector_of_occurs D.X D.lowest.1)
  obtain ⟨x,hx,h0⟩ := D.component_nonzero he hne (D.space_pure D.τ) hs
  have hp := D.tensor_sign (S := D.G.space D.X D.τ) 1
    (fun v hv hn ↦ by simpa using D.norm v hv hn) x hx.2 h0
  rw [one_mul] at hp
  exact D.tensorForm.normalize D.tensor_symm _ hx hp

/-- The full multiplicity of θ is seen by the auxiliary trace form. -/
theorem detected_in_tensor {δ θ : D.Weight} {k l : Index D.p D.q}
    (he : θ.val = transfer δ.val k l) (hne : k ≠ l)
    (hneg : D.G.NegativeAt D.X D.H θ) :
    ∃ w ∈ D.tensorHighest δ, (D.tensorForm w w).re < 0 := by
  obtain ⟨S,hS,hn,h⟩ := D.negative_subspace hneg
  obtain ⟨w,hw,h0⟩ := D.component_nonzero (δ := δ) (reverse_transfer he) hne hS hn
  have hp := D.tensor_sign (S := S) (-1)
    (fun x hx hx' ↦ by simpa using h x hx hx') w hw.2 h0
  exact ⟨w,hw.1,by simpa using hp⟩

end Datum
end Upq
