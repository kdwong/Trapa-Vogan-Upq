import SharedGK.Modules.Basic

/-! The maximal algebraic subrepresentation of a space of functions on words. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups
namespace Langlands.HarishChandra.GK

universe u v
variable {K : Type} {g : Type v} [Group K] [LieRing g] [LieAlgebra ℂ g]
  (H : HarishChandraPair K g) {W : Type u} [AddCommGroup W] [Module ℂ W]

local notation "M" => FreeMonoid (K ⊕ g)

/-- Right translation on functions on the monoid of words. -/
def shifts (K g W : Type*) [AddCommGroup W] [Module ℂ W] :
    Representation ℂ (FreeMonoid (K ⊕ g)) (FreeMonoid (K ⊕ g) → W) where
  toFun m :=
    { toFun := fun f n ↦ f (n * m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun f ↦ funext fun n ↦ congrArg f (mul_one n)
  map_mul' m l := LinearMap.ext fun f ↦ funext fun n ↦ congrArg f (mul_assoc n m l).symm

variable (D : Submodule ℂ (FreeMonoid (K ⊕ g) → W))

/-- All translates must obey the chosen linear conditions and the defining
relations of the Harish–Chandra pair. -/
def solutionSpace : Subrepresentation (shifts K g W) where
  toSubmodule := {
    carrier := { f | ∀ m, shifts K g W m f ∈ D ⊓ relationSpace H (shifts K g W) }
    zero_mem' := by intro m; rw [map_zero]; exact Submodule.zero_mem _
    add_mem' := by
      intro f h hf hh m
      rw [map_add]
      exact Submodule.add_mem _ (hf m) (hh m)
    smul_mem' := by
      intro a f hf m
      rw [map_smul]
      exact Submodule.smul_mem _ a (hf m) }
  apply_mem_toSubmodule := by
    intro m f hf n
    change shifts K g W n (shifts K g W m f) ∈ D ⊓ relationSpace H (shifts K g W)
    rw [← Module.End.mul_apply, ← map_mul]
    exact hf _

/-- The largest joint subrepresentation contained in the prescribed subspace. -/
def solutions : GK.{max u v} H := by
  let S := solutionSpace H D
  refine ⟨Rep.of S.toRepresentation, (exists_joint_iff H _).mpr fun v ↦ ?_⟩
  obtain ⟨p, hp⟩ := S.toSubmodule.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.toSubmodule.subtype_injective)
  have h : Relations H (shifts K g W) v.val := by
    have e := (v.property 1).2
    rw [map_one] at e
    exact e
  exact h.map p v (fun m ↦ LinearMap.congr_fun hp (S.toRepresentation m v))

/-- Evaluation at the empty word. -/
def evaluate : (solutions H D).V →ₗ[ℂ] W where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem solution_mem (v : (solutions H D).V) : v.val ∈ D := by
  have h := (v.property 1).1
  rw [map_one] at h
  exact h

theorem evaluate_translate (v : (solutions H D).V) (m : M) :
    evaluate H D ((solutions H D).obj.ρ m v) = v.val m :=
  congrArg v.val (one_mul m)

variable {H} {X : GK.{max u v} H}

/-- Matrix coefficients of the action with values in a complex vector space. -/
def coefficients (f : X.V →ₗ[ℂ] W) : X.V →ₗ[ℂ] (M → W) where
  toFun v m := f (X.obj.ρ m v)
  map_add' v w := funext fun m ↦ by simp
  map_smul' a v := funext fun m ↦ by simp

theorem shift_coefficients (f : X.V →ₗ[ℂ] W) (v : X.V) (m : M) :
    shifts K g W m (coefficients (X := X) f v) =
      coefficients (X := X) f (X.obj.ρ m v) :=
  funext fun n ↦ congrArg f (DFunLike.congr_fun (map_mul X.obj.ρ n m) v)

/-- The universal lift sends a vector to the function of all its translates. -/
def extend (f : X.V →ₗ[ℂ] W) (hf : ∀ v, coefficients (X := X) f v ∈ D) :
    X ⟶ solutions H D := by
  let i := coefficients (X := X) f
  have hi (v : X.V) : i v ∈ (solutionSpace H D).toSubmodule := by
    intro m
    rw [show shifts K g W m (i v) = i (X.obj.ρ m v) from shift_coefficients f v m]
    exact ⟨hf _, (X.generator_relations _).map i _ (fun n ↦ (shift_coefficients f _ n).symm)⟩
  refine ObjectProperty.homMk (Rep.ofHom ⟨i.codRestrict _ hi, fun m ↦ LinearMap.ext fun v ↦ ?_⟩)
  exact Subtype.ext (shift_coefficients f v m).symm

theorem evaluate_extend (f : X.V →ₗ[ℂ] W) (hf : ∀ v, coefficients (X := X) f v ∈ D)
    (v : X.V) : evaluate H D (linear (extend D f hf) v) = f v :=
  congrArg f (DFunLike.congr_fun (map_one X.obj.ρ) v)

theorem solutions_hom_ext {a b : X ⟶ solutions H D}
    (h : ∀ v, evaluate H D (linear a v) = evaluate H D (linear b v)) : a = b := by
  apply hom_ext
  refine LinearMap.ext fun v ↦ Subtype.ext (funext fun m ↦ ?_)
  have e := h (X.obj.ρ m v)
  have comm (f : X ⟶ solutions H D) :
      linear f (X.obj.ρ m v) = (solutions H D).obj.ρ m (linear f v) :=
    Rep.hom_comm_apply f.hom m v
  rw [comm a, comm b, evaluate_translate, evaluate_translate] at e
  exact e

end Langlands.HarishChandra.GK
