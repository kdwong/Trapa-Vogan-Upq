import Upq.ProductPieri
import Upq.TensorProjection
import Upq.Commutation
import Upq.Contributions

/-! # Compact support of the two orbits in Lemma 2.1 -/

noncomputable section
namespace Upq.Datum
open Upq.Compact TensorPair
variable (D : Datum) {δ μ : D.Weight} {i j : Index D.p D.q}

theorem first_support (he : δ.val = transfer D.τ.val j i) (hne : i ≠ j)
    {v : D.ArraySpace} (hv : v ∈ D.component δ D.τ)
    {A : Module.End ℂ D.ArraySpace} (hA : A ∈ firstAlgebra D.unitAction sign)
    (hm : D.project μ (A v) ≠ 0) : ∃ k, μ.val = transfer D.τ.val k i := by
  obtain ⟨ν,hν,hcol⟩ := column_type D.rational (D.space_pure D.τ) he hne hv
  obtain ⟨L,hL,ha⟩ := first_slices D.matrix_units hA
  obtain ⟨a,ha'⟩ := Function.ne_iff.mp hm
  obtain ⟨b,hb'⟩ := Function.ne_iff.mp ha'
  let x := transpose (D.project μ (A v)) b
  have hx : x ≠ 0 := fun h ↦ hb' (congrFun h a)
  have h₁ : transpose (A v) b ∈ isotype (dual D.unitAction) ν := by
    rw [ha]
    exact hL.map_isotype (hcol b)
  have h₂ : x ∈ isotype (dual D.unitAction) ν :=
    (D.resolution.equivariant μ).dual_map.map_isotype h₁
  have h₃ : x ∈ intermediate (dual D.unitAction) ν (D.G.space D.X μ) :=
    ⟨h₂,fun k ↦ D.projected_mem μ (A v) k b⟩
  have hstep := (External.compactPieri D.rational).1.isotype_step D.rational.dual_rep
    (D.space_pure μ) (D.space_pure μ).1.dual_copies h₃ hx
  exact hstep.shares_negative hν

theorem second_support (he : δ.val = transfer D.τ.val j i) (hne : i ≠ j)
    {v : D.ArraySpace} (hv : v ∈ D.component δ D.τ)
    {B : Module.End ℂ D.ArraySpace} (hB : B ∈ secondAlgebra D.unitAction sign)
    (hm : D.project μ (B v) ≠ 0) : ∃ l, μ.val = transfer D.τ.val j l := by
  obtain ⟨ν,hν,hrow⟩ := row_type D.rational (D.space_pure D.τ) he hne hv
  obtain ⟨L,hL,hb⟩ := second_slices D.matrix_units hB
  obtain ⟨a,ha'⟩ := Function.ne_iff.mp hm
  let x := D.project μ (B v) a
  have h₁ : B v a ∈ isotype (defining D.unitAction) ν := by
    have he' : B v a = L (v a) := hb v a
    rw [he']
    exact hL.map_isotype (hrow a)
  have h₂ : x ∈ isotype (defining D.unitAction) ν :=
    (D.resolution.equivariant μ).defining_map.map_isotype h₁
  have h₃ : x ∈ intermediate (defining D.unitAction) ν (D.G.space D.X μ) :=
    ⟨h₂,fun k ↦ D.projected_mem μ (B v) a k⟩
  have hstep := (External.compactPieri D.rational).2.isotype_step D.rational.defining_rep
    (D.space_pure μ) (D.space_pure μ).1.defining_copies h₃ ha'
  exact hstep.shares_positive hν

theorem common_support (he : δ.val = transfer D.τ.val j i) (hne : i ≠ j)
    (hδ : ¬ D.G.Occurs D.X δ) {v : D.ArraySpace} (hv : v ∈ D.component δ D.τ)
    {A B : Module.End ℂ D.ArraySpace}
    (hA : A ∈ firstAlgebra D.unitAction sign) (hB : B ∈ secondAlgebra D.unitAction sign)
    (hb : D.project μ (B v) ≠ 0) (ha : D.project μ (A v) ≠ 0) : μ = D.τ := by
  obtain ⟨k,hk⟩ := D.first_support he hne hv hA ha
  obtain ⟨l,hl⟩ := D.second_support he hne hv hB hb
  by_cases hki : k = i
  · rw [hki,transfer_same] at hk
    exact Subtype.ext hk
  · have hj := (transfer_unique _ hki (hk.symm.trans hl)).1
    rw [hj, ← he] at hk
    have ht : μ = δ := Subtype.ext hk
    exact False.elim (hδ (ht ▸ D.projected_occurs hb))

theorem orbit_nonnegative (he : δ.val = transfer D.τ.val j i) (hne : i ≠ j)
    (hδ : ¬ D.G.Occurs D.X δ) (ht : D.G.FirstTests D.X D.H D.τ)
    {v : D.ArraySpace} (hv : v ∈ D.component δ D.τ) (hn : D.tensorForm v v = 1)
    (w : D.ArraySpace) (hw : w ∈ cyclic D.unitAction v) : 0 ≤ (D.tensorForm w w).re := by
  refine double_nonnegative D.tensorForm (firstAlgebra D.unitAction sign)
    (secondAlgebra D.unitAction sign) v D.tensor_symm
    (first_adjoint _ _ _ D.unit_adjoint sign_real)
    (second_adjoint _ _ _ D.unit_adjoint sign_real) ?_ ?_ ?_ ?_ w hw
  · intro A hA B hB
    exact commute_at_missing D.matrix_units (D.no_highest hδ) hA hB v hv.1
  · intro B hB A hA
    exact D.pairing_via_line hv hn (D.component_line he hne)
      ((second_intertwines D.matrix_units hB).map_highest hv.1)
      (fun _ hb ha ↦ D.common_support he hne hδ hv hA hB hb ha)
  · intro A hA
    apply D.nonnegative_support
    intro μ hm
    obtain ⟨k,hk⟩ := D.first_support he hne hv hA hm
    exact D.nonnegative_transfer ht (D.projected_occurs hm) k i hk
  · intro B hB
    apply D.nonnegative_support
    intro μ hm
    obtain ⟨l,hl⟩ := D.second_support he hne hv hB hm
    exact D.nonnegative_transfer ht (D.projected_occurs hm) j l hl

/-- The spanning assertion (4) left after the compact and Hermitian arguments. -/
def Cyclicity : Prop := ∀ (X : Datum) (δ : X.Weight) (i j : Index X.p X.q), i ≠ j →
  δ.val = transfer X.τ.val j i → ¬ X.G.Occurs X.X δ →
    ∀ v ∈ X.component δ X.τ, X.tensorForm v v = 1 → X.tensorHighest δ ≤ cyclic X.unitAction v

theorem double_transfer_of_cyclicity (hcyc : Cyclicity) : DoubleTransfer := by
  intro X S hc ht ζ θ i j k l hi hj hk hl he hθ
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  have hkl : k ≠ l := fun h ↦ hl (h ▸ hk)
  have hz := X.excluded_across_cut hc hi hj ζ he
  obtain ⟨v,hv,hn⟩ := X.unit_vector he hij
  apply (X.G.nonnegative_iff X.X X.H θ).mpr
  intro hneg
  obtain ⟨w,hw,hlt⟩ := X.detected_in_tensor hθ hkl hneg
  exact hlt.not_ge (X.orbit_nonnegative he hij hz ht hv hn w
    (hcyc X ζ i j hij he hz v hv hn hw))

end Upq.Datum
