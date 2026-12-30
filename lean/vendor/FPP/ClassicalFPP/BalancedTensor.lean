import SharedGK.Modules.Basic
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.BalancedTensor

variable {R M N W : Type*}
  [AddCommGroup R] [Module ℂ R] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup W] [Module ℂ W]
  (right : R →ₗ[ℂ] Module.End ℂ M) (left : R →ₗ[ℂ] Module.End ℂ N)

/-- The span of the relations that identify right multiplication on the first
factor with left multiplication on the second factor. -/
def relations : Submodule ℂ (M ⊗[ℂ] N) :=
  Submodule.span ℂ (Set.range fun p : M × R × N ↦
    right p.2.1 p.1 ⊗ₜ[ℂ] p.2.2 - p.1 ⊗ₜ[ℂ] left p.2.1 p.2.2)

/-- The tensor product over a possibly nonunital algebra acting on both factors. -/
abbrev Carrier := (M ⊗[ℂ] N) ⧸ relations right left

/-- The class of a pure tensor. -/
def mk (m : M) (n : N) : Carrier right left :=
  (relations right left).mkQ (m ⊗ₜ[ℂ] n)

theorem mk_balance (m : M) (r : R) (n : N) :
    mk right left (right r m) n = mk right left m (left r n) := by
  apply sub_eq_zero.mp
  change (relations right left).mkQ _ - (relations right left).mkQ _ = 0
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨(m, r, n), rfl⟩

/-- A balanced bilinear map factors through the balanced tensor product. -/
def lift (b : M →ₗ[ℂ] N →ₗ[ℂ] W) (hb : ∀ m r n, b (right r m) n = b m (left r n)) :
    Carrier right left →ₗ[ℂ] W :=
  (relations right left).liftQ (TensorProduct.lift b) <| by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨m, r, n⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hb, sub_self]

@[simp] theorem lift_mk (b : M →ₗ[ℂ] N →ₗ[ℂ] W)
    (hb : ∀ m r n, b (right r m) n = b m (left r n)) (m : M) (n : N) :
    lift right left b hb (mk right left m n) = b m n := rfl

theorem hom_ext {f g : Carrier right left →ₗ[ℂ] W}
    (h : ∀ m n, f (mk right left m n) = g (mk right left m n)) : f = g := by
  have e : f.comp (relations right left).mkQ = g.comp (relations right left).mkQ :=
    TensorProduct.ext' h
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := (relations right left).mkQ_surjective x
  exact LinearMap.congr_fun e x

private def descendLeft (F : Module.End ℂ M)
    (hF : ∀ r m, F (right r m) = right r (F m)) : Module.End ℂ (Carrier right left) :=
  lift right left ((TensorProduct.curry (relations right left).mkQ).comp F) <| by
    intro m r n
    change mk right left (F (right r m)) n = mk right left (F m) (left r n)
    rw [hF, mk_balance]

@[simp] private theorem descendLeft_mk (F : Module.End ℂ M)
    (hF : ∀ r m, F (right r m) = right r (F m)) (m : M) (n : N) :
    descendLeft right left F hF (mk right left m n) = mk right left (F m) n := rfl

/-- A commuting left action on the first factor descends to the balanced tensor product. -/
def leftAction {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (a : A →ₙₐ[ℂ] Module.End ℂ M) (ha : ∀ x r m, a x (right r m) = right r (a x m)) :
    A →ₙₐ[ℂ] Module.End ℂ (Carrier right left) where
  toFun x := descendLeft right left (a x) (ha x)
  map_zero' := hom_ext right left fun m n ↦ by
    rw [descendLeft_mk]
    simp only [map_zero, LinearMap.zero_apply, mk, TensorProduct.zero_tmul]
  map_add' x y := hom_ext right left fun m n ↦ by
    simp only [LinearMap.add_apply, descendLeft_mk]
    simp only [map_add, LinearMap.add_apply, mk, TensorProduct.add_tmul]
  map_smul' k x := hom_ext right left fun m n ↦ by
    simp only [LinearMap.smul_apply, descendLeft_mk, MonoidHom.id_apply]
    simp only [map_smul, LinearMap.smul_apply, mk, ← TensorProduct.smul_tmul']
  map_mul' x y := hom_ext right left fun m n ↦ by
    simp only [descendLeft_mk, map_mul, Module.End.mul_apply]

@[simp] theorem leftAction_mk {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (a : A →ₙₐ[ℂ] Module.End ℂ M) (ha : ∀ x r m, a x (right r m) = right r (a x m))
    (x : A) (m : M) (n : N) :
    leftAction right left a ha x (mk right left m n) = mk right left (a x m) n := rfl

/-- A directed family of identities on individual vectors of the first factor
also fixes individual vectors of the balanced tensor product. -/
theorem exists_localUnit_leftAction {A ι : Type*} [NonUnitalRing A] [Module ℂ A] [DecidableEq ι]
    (a : A →ₙₐ[ℂ] Module.End ℂ M) (ha : ∀ x r m, a x (right r m) = right r (a x m))
    (e : Finset ι → A) (he : ∀ m, ∃ s, ∀ t, s ⊆ t → a (e t) m = m)
    (v : Carrier right left) :
    ∃ s, ∀ t, s ⊆ t → leftAction right left a ha (e t) v = v := by
  obtain ⟨z, rfl⟩ := (relations right left).mkQ_surjective v
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ _ ↦ by simp only [map_zero]⟩
  | tmul m n =>
    obtain ⟨s, hs⟩ := he m
    refine ⟨s, fun t ht ↦ ?_⟩
    change leftAction right left a ha (e t) (mk right left m n) = mk right left m n
    rw [leftAction_mk, hs t ht]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s ∪ t, fun u hu ↦ by
      simp only [map_add, hs u (Finset.subset_union_left.trans hu), ht u (Finset.subset_union_right.trans hu)]⟩

section MapRight

variable {N' N'' : Type*} [AddCommGroup N'] [Module ℂ N'] [AddCommGroup N''] [Module ℂ N'']
  (left' : R →ₗ[ℂ] Module.End ℂ N') (left'' : R →ₗ[ℂ] Module.End ℂ N'')

/-- A map intertwining the left actions on the second factors induces a map of balanced tensors. -/
def mapRight (f : N →ₗ[ℂ] N') (hf : ∀ r n, f (left r n) = left' r (f n)) :
    Carrier right left →ₗ[ℂ] Carrier right left' :=
  lift right left ((TensorProduct.curry (relations right left').mkQ).compl₁₂ LinearMap.id f) <| by
    intro m r n
    change mk right left' (right r m) (f n) = mk right left' m (f (left r n))
    rw [hf, mk_balance]

@[simp] theorem mapRight_mk (f : N →ₗ[ℂ] N') (hf : ∀ r n, f (left r n) = left' r (f n))
    (m : M) (n : N) :
    mapRight right left left' f hf (mk right left m n) = mk right left' m (f n) := rfl

@[simp] theorem mapRight_id :
    mapRight right left left LinearMap.id (fun _ _ ↦ rfl) = LinearMap.id :=
  hom_ext right left fun _ _ ↦ rfl

theorem mapRight_comp (f : N →ₗ[ℂ] N') (hf : ∀ r n, f (left r n) = left' r (f n))
    (g : N' →ₗ[ℂ] N'') (hg : ∀ r n, g (left' r n) = left'' r (g n)) :
    mapRight right left left'' (g.comp f) (fun r n ↦ (congrArg g (hf r n)).trans (hg r (f n))) =
      (mapRight right left' left'' g hg).comp (mapRight right left left' f hf) :=
  hom_ext right left fun _ _ ↦ rfl

theorem mapRight_leftAction {A : Type*} [NonUnitalRing A] [Module ℂ A]
    (a : A →ₙₐ[ℂ] Module.End ℂ M) (ha : ∀ x r m, a x (right r m) = right r (a x m))
    (f : N →ₗ[ℂ] N') (hf : ∀ r n, f (left r n) = left' r (f n)) (x : A) :
    (mapRight right left left' f hf).comp (leftAction right left a ha x) =
      (leftAction right left' a ha x).comp (mapRight right left left' f hf) :=
  hom_ext right left fun _ _ ↦ rfl

end MapRight

end ClassicalFPP.BalancedTensor

