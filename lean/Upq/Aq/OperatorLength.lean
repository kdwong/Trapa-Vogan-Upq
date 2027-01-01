import Mathlib.RingTheory.FiniteLength
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Analysis.Complex.Basic

/-! # Finite length for a family of linear operators -/

noncomputable section
open Function
namespace Upq.Aq.Operators

variable {ι V W T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup T] [Module ℂ T] {A : ι → Module.End ℂ V}
  {B : ι → Module.End ℂ W} {C : ι → Module.End ℂ T}

abbrev action (A : ι → Module.End ℂ V) : Module (FreeAlgebra ℂ ι) V :=
  Module.compHom V (FreeAlgebra.lift ℂ A).toRingHom

/-- A subspace is a submodule for the free algebra precisely when
it is stable under each member of the family. -/
def FiniteLength (A : ι → Module.End ℂ V) : Prop :=
  let _ := action A
  IsFiniteLength (FreeAlgebra ℂ ι) V

def Hom (A : ι → Module.End ℂ V) (B : ι → Module.End ℂ W) (f : V →ₗ[ℂ] W) : Prop :=
  ∀ i v, f (A i v) = B i (f v)

def Hom.map {f : V →ₗ[ℂ] W} (hf : Hom A B f) :
    let _ := action A
    let _ := action B
    V →ₗ[FreeAlgebra ℂ ι] W := by
  let _ := action A
  let _ := action B
  refine { toFun := f, map_add' := f.map_add, map_smul' := ?_ }
  intro a
  change ∀ x, f (FreeAlgebra.lift ℂ A a x) = FreeAlgebra.lift ℂ B a (f x)
  induction a with
  | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i => simpa only [FreeAlgebra.lift_ι_apply] using hf i
  | add a b ha hb => intro x; simp only [map_add,LinearMap.add_apply,ha,hb]
  | mul a b ha hb => intro x; simp only [map_mul,Module.End.mul_apply,ha,hb]

theorem FiniteLength.pull (hb : FiniteLength B) {f : V →ₗ[ℂ] W}
    (hf : Hom A B f) (hi : Injective f) : FiniteLength A := by
  let _ := action A
  let _ := action B
  exact IsFiniteLength.of_injective (f := hf.map) hb hi

theorem FiniteLength.push (ha : FiniteLength A) {f : V →ₗ[ℂ] W}
    (hf : Hom A B f) (hs : Surjective f) : FiniteLength B := by
  let _ := action A
  let _ := action B
  exact IsFiniteLength.of_surjective (f := hf.map) ha hs

theorem extension {f : V →ₗ[ℂ] W} {g : W →ₗ[ℂ] T} (hf : Hom A B f) (hg : Hom B C g)
    (he : LinearMap.range f = LinearMap.ker g)
    (ha : FiniteLength A) (hc : FiniteLength C) : FiniteLength B := by
  let _ := action A
  let _ := action B
  let _ := action C
  obtain ⟨a,b⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp ha
  obtain ⟨c,d⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hc
  have e : LinearMap.range hf.map = LinearMap.ker hg.map :=
    Submodule.ext fun x ↦ show x ∈ LinearMap.range f ↔ x ∈ LinearMap.ker g from he ▸ Iff.rfl
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_range_eq_ker _ _ e,isArtinian_of_range_eq_ker _ _ e⟩

theorem of_simple (hs : ∀ S : Submodule ℂ V,
    (∀ i v, v ∈ S → A i v ∈ S) → S = ⊥ ∨ S = ⊤) : FiniteLength A := by
  let _ := action A
  cases subsingleton_or_nontrivial V
  · exact IsFiniteLength.of_subsingleton
  let _ : IsScalarTower ℂ (FreeAlgebra ℂ ι) V := IsScalarTower.of_algebraMap_smul fun c x ↦ by
    change FreeAlgebra.lift ℂ A (algebraMap ℂ _ c) x = c • x
    simp [Algebra.algebraMap_eq_smul_one]
  have : IsSimpleModule (FreeAlgebra ℂ ι) V := by
    apply (isSimpleModule_iff _ _).mpr
    apply IsSimpleOrder.of_forall_eq_top
    intro S hn
    have h : S.restrictScalars ℂ = ⊤ := by
      refine (hs _ ?_).resolve_left (by simpa using hn)
      intro i v hv
      have hx : FreeAlgebra.lift ℂ A (FreeAlgebra.ι ℂ i) v ∈ S :=
        S.smul_mem (FreeAlgebra.ι ℂ i) hv
      rwa [FreeAlgebra.lift_ι_apply] at hx
    exact top_unique fun v _ ↦ show v ∈ S.restrictScalars ℂ by rw [h]; trivial
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,inferInstance⟩

end Upq.Aq.Operators
end
