import ClassicalFPP.RightDerivedShortExact
import Upq.Aq.LongSeries

/-! # The long exact sequence of right derived functors on composition classes -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q}
  {W X Y Z U V : Representations.{0} G.pair} {A B C : Virtual G}

open CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory ClassicalFPP.RightDerived

variable {E : Type*} [Category E] [Abelian E] [EnoughInjectives E]

open private ClassicalFPP.RightDerived.derivedSingleTriangle
  ClassicalFPP.RightDerived.derivedSingleTriangle_distinguished from ClassicalFPP.RightDerivedShortExact in
set_option maxHeartbeats 900000 in
theorem derived_classes (F : E ⥤ Representations.{0} G.pair) [F.Additive]
    (S : ShortComplex E) (hS : S.ShortExact) (A C : ℕ → Virtual G) (n : ℕ)
    (hA : ∀ j, Series G ((F.rightDerived j).obj S.X₂) (A j))
    (hC : ∀ j, Series G ((F.rightDerived j).obj S.X₃) (C j))
    (ha : ∀ j > n, Subsingleton ((F.rightDerived j).obj S.X₂).V)
    (hc : ∀ j > n, Subsingleton ((F.rightDerived j).obj S.X₃).V) :
    Connecting (fun j ↦ (F.rightDerived j).obj S.X₁) A C n := by
  let _ := HasDerivedCategory.standard E
  let _ := HasDerivedCategory.standard (Representations.{0} G.pair)
  let T := ClassicalFPP.RightDerived.derivedSingleTriangle F S hS
  have ht : T ∈ distTriang (DerivedCategory (Representations.{0} G.pair)) :=
    ClassicalFPP.RightDerived.derivedSingleTriangle_distinguished F S hS
  let H := fun j : ℕ ↦ DerivedCategory.homologyFunctor (Representations.{0} G.pair) (j:ℤ)
  let e := fun j ↦ totalOnInjectives_singleHomologyNatIso F j
  let i := fun j ↦ (H j).map T.mor₁
  let f := fun j ↦ (H j).map T.mor₂
  let d := fun j : ℕ ↦ HomologySequence.δ T (j:ℤ) ((j+1:ℕ) : ℤ)
  have hm : Mono (i 0) := by
    have hz : IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj T.obj₃) :=
      totalOnInjectives_singleHomology_isZero_of_neg F S.X₃ (-1) (by decide)
    exact (HomologySequence.mono_homologyMap_mor₁_iff T ht (-1) ((0:ℕ):ℤ)).mpr (hz.eq_of_src _ _)
  have h₁ (j : ℕ) : (linearMap (d j)).range = (linearMap (i (j+1))).ker :=
    (shortComplex_exact_iff_range _).mp (HomologySequence.exact₁ T ht (j:ℤ) ((j+1:ℕ) : ℤ))
  have h₂ (j : ℕ) : (linearMap (i j)).range = (linearMap (f j)).ker :=
    (shortComplex_exact_iff_range _).mp (HomologySequence.exact₂ T ht (j:ℤ))
  have h₃ (j : ℕ) : (linearMap (f j)).range = (linearMap (d j)).ker :=
    (shortComplex_exact_iff_range _).mp (HomologySequence.exact₃ T ht (j:ℤ) ((j+1:ℕ) : ℤ))
  obtain ⟨B,R,hB,hb,h₀,hr,he⟩ := longSeries (G := G) (n := n) i f d (injective_of_mono _)
    h₁ h₂ h₃ (fun j ↦ (hA j).of_iso ((e j).app S.X₂)) (fun j ↦ (hC j).of_iso ((e j).app S.X₃))
    (fun j hj ↦ by have := ha j hj; exact (injective_of_mono ((e j).app S.X₂).hom).subsingleton)
    (fun j hj ↦ by have := hc j hj; exact (injective_of_mono ((e j).app S.X₃).hom).subsingleton)
  refine ⟨B,R,fun j ↦ (hB j).of_iso ((e j).app S.X₁).symm,?_,h₀,hr,he⟩
  intro j hj
  exact ⟨fun x y ↦ (injective_of_mono ((e j).app S.X₁).inv) ((hb j hj).elim _ _)⟩

end Upq.Aq.Pf
end
