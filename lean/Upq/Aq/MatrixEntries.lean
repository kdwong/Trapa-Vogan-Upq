import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces

/-! # Coordinates on subspaces supported on a set of matrix entries -/

noncomputable section
open scoped Classical
namespace Upq.Aq.Central
attribute [local instance 100] LieRing.ofAssociativeRing
variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
section
variable {n : ℕ}
variable (E : g ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ) (R : Fin n → Fin n → Prop)

section
def Entries (u : Submodule ℂ g) : Prop :=
  ∀ x : g, x ∈ u ↔ ∀ i j, ¬R i j → E x i j = 0

abbrev Slots := {a : Fin n × Fin n // R a.1 a.2}

variable (u : Submodule ℂ g)

def restrict : u →ₗ[ℂ] (Slots R → ℂ) :=
  LinearMap.pi fun a ↦ (Matrix.entryLinearMap ℂ ℂ a.val.1 a.val.2).comp
    (E.toLinearEquiv.toLinearMap.comp u.subtype)

theorem restrict_bijective (h : Entries E R u) : Function.Bijective (restrict E R u) := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply E.toLinearEquiv.injective
    change E x.val = E y.val
    ext i j
    by_cases hr : R i j
    · exact congrFun he ⟨(i,j),hr⟩
    rw [(h _).mp x.property i j hr,(h _).mp y.property i j hr]
  intro f
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if hr : R i j then f ⟨(i,j),hr⟩ else 0
  have ha : E.symm A ∈ u := by
    rw [h,E.apply_symm_apply]
    exact fun _ _ hr ↦ dif_neg hr
  refine ⟨⟨_,ha⟩,?_⟩
  funext a
  change E (E.symm A) a.val.1 a.val.2 = _
  rw [E.apply_symm_apply]
  exact dif_pos a.property

def coordinates (h : Entries E R u) : u ≃ₗ[ℂ] (Slots R → ℂ) :=
  LinearEquiv.ofBijective _ (restrict_bijective E R u h)

def basis (h : Entries E R u) : Module.Basis (Slots R) ℂ u :=
  (Pi.basisFun ℂ (Slots R)).map (coordinates E R u h).symm

theorem coordinates_symm (h : Entries E R u) (a : Slots R) :
    E ((coordinates E R u h).symm (Pi.single a 1)).val = Matrix.single a.val.1 a.val.2 1 := by
  let F := coordinates E R u h
  let v := F.symm (Pi.single a 1)
  ext i j
  rw [Matrix.single_apply]
  by_cases hr : R i j
  · let b : Slots R := ⟨(i,j),hr⟩
    change F v b = _
    rw [show F v = Pi.single a 1 from F.apply_symm_apply _,Pi.single_apply]
    have he : b = a ↔ a.val.1 = i ∧ a.val.2 = j := by
      rw [eq_comm,Subtype.ext_iff,Prod.ext_iff]
    simp only [he]
  rw [(h _).mp v.property i j hr,if_neg]
  rintro ⟨rfl,rfl⟩
  exact hr a.property

theorem unit (h : Entries E R u) (a : Slots R) :
    E (basis E R u h a).val = Matrix.single a.val.1 a.val.2 1 := by
  rw [basis,Module.Basis.map_apply,Pi.basisFun_apply,coordinates_symm]

end

theorem complementary {u v : Submodule ℂ g} (h : Entries E R u)
    (hv : ∀ x, x ∈ v ↔ ∀ i j, R i j → E x i j = 0) : IsCompl u v := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    apply E.toLinearEquiv.injective
    change E x = E 0
    rw [map_zero]
    ext i j
    by_cases hr : R i j
    · exact (hv _).mp hy i j hr
    exact (h _).mp hx i j hr
  apply codisjoint_iff.mpr
  apply Submodule.eq_top_iff'.mpr
  intro x
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦
    if R i j then E x i j else 0
  let y := E.symm A
  have he : E y = A := E.apply_symm_apply _
  refine Submodule.mem_sup.mpr ⟨y,(h _).mpr ?_,x-y,(hv _).mpr ?_,add_sub_cancel _ _⟩
  · intro i j hr
    rw [he]
    exact if_neg hr
  intro i j hr
  rw [map_sub,he,Matrix.sub_apply]
  exact sub_eq_zero.mpr (if_pos hr).symm

end
end Upq.Aq.Central
end
