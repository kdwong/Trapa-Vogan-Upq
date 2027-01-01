import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Exactness of a finite tensor product in one variable -/

noncomputable section
open Function
open scoped TensorProduct
namespace Upq.Aq.Operators
variable {K ι : Type} [Field K] [DecidableEq ι]
  {V W T : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
  [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]

/-- The three families need only be isomorphic outside the specified factor. -/
theorem tensor_exact (i : ι) (f : ∀ j, V j →ₗ[K] W j) (g : ∀ j, W j →ₗ[K] T j)
    (hf : ∀ j, Injective (f j)) (hg : ∀ j, Surjective (g j))
    (h : LinearMap.range (f i) = LinearMap.ker (g i))
    (hb : ∀ j, j ≠ i → Surjective (f j) ∧ Injective (g j)) :
    LinearMap.range (PiTensorProduct.map f) = LinearMap.ker (PiTensorProduct.map g) := by
  choose p hp using fun j ↦ (f j).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hf j))
  choose q hq using fun j ↦ Module.projective_lifting_property (g j) LinearMap.id (hg j)
  let t := (q i).comp (g i)
  let r := (p i).comp (LinearMap.id - t)
  let d (j) := (LinearMap.id : Module.End K (W j))
  have e : (f i).comp r + t = d i := by
    apply LinearMap.ext
    intro x
    have hx : x - t x ∈ LinearMap.range (f i) := by
      rw [h,LinearMap.mem_ker,map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun (hq i) (g i x)).symm
    obtain ⟨y,hy⟩ := hx
    change f i (p i (x - t x)) + t x = x
    rw [← hy,show p i (f i y) = y from LinearMap.congr_fun (hp i) y,hy,sub_add_cancel]
  have a : (fun j ↦ (f j).comp (update p i r j)) = update d i ((f i).comp r) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    rw [update_of_ne hj,update_of_ne hj]
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (hb j hj).1 x
    exact congrArg (f j) (LinearMap.congr_fun (hp j) y)
  have b : (fun j ↦ (q j).comp (g j)) = update d i t := by
    funext j
    by_cases hj : j = i
    · subst j; simp [t]
    rw [update_of_ne hj]
    exact LinearMap.ext fun x ↦ (hb j hj).2 (LinearMap.congr_fun (hq j) _)
  have he : (PiTensorProduct.map f).comp (PiTensorProduct.map (update p i r)) +
      (PiTensorProduct.map q).comp (PiTensorProduct.map g) = LinearMap.id := by
    rw [← PiTensorProduct.map_comp,← PiTensorProduct.map_comp,a,b,
      ← PiTensorProduct.map_update_add,e,update_eq_self]
    exact PiTensorProduct.map_id
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff,← PiTensorProduct.map_comp]
    exact (PiTensorProduct.mapMultilinear K V T).map_coord_zero i
      (LinearMap.range_le_ker_iff.mp h.le)
  intro x hx
  have e' := LinearMap.congr_fun he x
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,
    map_zero,add_zero,LinearMap.id_apply] at e'
  exact ⟨_,e'⟩

end Upq.Aq.Operators
end
