import Upq.Aq.FixedCounit
import Upq.Aq.Acyclic
import Upq.Aq.Transfer

/-! # The two augmented resolutions, with the coefficient object in degree zero -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {C B g : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} {M : GKCoordinates B g} [M.Presentation]
open Representations
open LieCochain
namespace SplitPair
local notation "𝟙₀" => relativePairTrivial M

section
structure Source (S : SplitPair P M) where
  j : CategoryTheory.ProjectiveResolution (relativePairTrivial M)
  finite : ∀ i, FiniteGenerators (j.complex.X i)
  upper : ∀ i, S.TopOnly (j.complex.X i)

variable {S : SplitPair P M} (J : Source S)
  {Z : Representations.{0} M} (K : CategoryTheory.InjectiveResolution Z)

namespace Source

def X : ℕ → Representations.{0} M
  | 0 => 𝟙₀
  | i+1 => J.j.complex.X i

def d : ∀ i, J.X (i+1) ⟶ J.X i
  | 0 => J.j.π.f 0
  | i+1 => J.j.complex.d (i+1) i

instance proj (i : ℕ) : Projective (J.X (i+1)) := J.j.projective i
instance epi : Epi (J.d 0) := inferInstanceAs (Epi (J.j.π.f 0))

theorem sq (i : ℕ) : J.d (i+1) ≫ J.d i = 0 := by
  cases i with
  | zero => exact J.j.complex_d_comp_π_f_zero
  | succ i => exact J.j.complex.d_comp_d _ _ _

theorem exact (i : ℕ) : (ShortComplex.mk (J.d (i+1)) (J.d i) (J.sq i)).Exact := by
  cases i with
  | zero => exact J.j.exact₀
  | succ i => exact J.j.exact_succ i

theorem lift [P.Presentation] (i : ℕ) (V : Representations.{0} M) [Injective V] (f : J.X (i+1) ⟶ S.top V)
    (h : J.d (i+1) ≫ f = 0) : ∃ u, J.d i ≫ u = f := by
  cases i with
  | zero =>
    have hE := J.exact 0
    exact ⟨_,hE.g_desc f h⟩
  | succ i =>
    exact S.acyclic _ (J.exact (i+1)) V (J.finite _) (J.upper i) f h

end Source
namespace Target

/-- The augmentation of the given injective resolution. -/
def Y : ℕ → Representations.{0} M
  | 0 => Z
  | i+1 => K.cocomplex.X i

def d : ∀ i, Y K i ⟶ Y K (i+1)
  | 0 => K.ι.f 0
  | i+1 => K.cocomplex.d i (i+1)

theorem sq (i) : d K i ≫ d K (i+1) = 0 := by
  cases i
  · exact K.ι_f_zero_comp_complex_d
  · exact K.cocomplex.d_comp_d _ _ _

theorem exact (i) : (ShortComplex.mk (d K i) (d K (i+1)) (sq K i)).Exact := by
  cases i
  · exact K.exact₀
  · exact K.exact_succ _

variable (S : SplitPair P M)
instance top_mono : Mono (S.topHom (d K 0)) :=
  mono_of_injective _ (injective_of_mono (K.ι.f 0))

theorem lift (i : ℕ) (V : Representations.{0} M) [Projective V] (f : V ⟶ S.top (Target.Y K (i+1)))
    (h : f ≫ S.topHom (Target.d K (i+1)) = 0) : ∃ u, u ≫ S.topHom (Target.d K i) = f := by
  have he := S.upper_exact _ (Target.exact K i)
  exact ⟨_,he.liftFromProjective_comp f h⟩

end Target
end

section
variable {S : SplitPair P M} (J : Source S)
  {Z : Representations.{0} M} (K : CategoryTheory.InjectiveResolution Z)
namespace Source
variable {i j : ℕ}

/-! ## The double complex Hom(J, αI), with the two augmented edges -/

abbrev entry (i j : ℕ) : ModuleCat.{0} ℂ :=
  ModuleCat.of ℂ (J.X i ⟶ S.top (Target.Y K j))

def horiz : ∀ i j, J.entry K i j →ₗ[ℂ] J.entry K (i+1) j
  | 0, 0 => 0
  | i+1, _ => Linear.leftComp ℂ _ (J.d (i+1))
  | 0, _+1 => Linear.leftComp ℂ _ (J.d 0)

def vert : ∀ i j, J.entry K i j →ₗ[ℂ] J.entry K i (j+1)
  | 0, 0 => 0
  | 0, j+1 => Linear.rightComp ℂ _ (S.topHom (Target.d K (j+1)))
  | _+1, j => Linear.rightComp ℂ _ (S.topHom (Target.d K j))

theorem rr (x : J.entry K i j) : J.horiz K _ _ (J.horiz K _ _ x) = 0 := by
  have h : J.d (i+1) ≫ J.d i ≫ x = 0 := by rw [← Category.assoc,J.sq,Limits.zero_comp]
  cases i <;> cases j
  · exact map_zero (J.horiz K 1 0)
  all_goals exact h

theorem uu (x : J.entry K i j) : J.vert K _ _ (J.vert K _ _ x) = 0 := by
  have h : (x ≫ S.topHom (Target.d K j)) ≫ S.topHom (Target.d K (j+1)) = 0 := by
    rw [Category.assoc,← S.upperRestriction.map_comp,Target.sq,Functor.map_zero,Limits.comp_zero]
  cases i <;> cases j
  · exact map_zero (J.vert K 0 1)
  all_goals exact h

theorem ru (x : J.entry K i j) :
    J.horiz K _ _ (J.vert K _ _ x) = J.vert K _ _ (J.horiz K _ _ x) := by
  have h := (Category.assoc (J.d i) x (S.topHom (Target.d K j))).symm
  cases i <;> cases j
  · exact (map_zero (J.horiz K 0 1)).trans (map_zero (J.vert K 1 0)).symm
  all_goals exact h

variable [P.Presentation]

def grid : Grid where
  V := J.entry K
  r := J.horiz K _ _
  u := J.vert K _ _
  rr := J.rr K
  uu := J.uu K
  ru := J.ru K
  ri := fun h ↦ (cancel_epi (J.d 0)).mp h
  ui := fun h ↦ (cancel_mono (S.topHom (Target.d K 0))).mp h
  re := by
    intro i j x h
    have : Injective (Target.Y K (j+1)) := K.injective j
    obtain ⟨t,ht⟩ := J.lift i (Target.Y K (j+1)) x h
    exact ⟨t,by cases i <;> exact ht⟩
  ue := by
    intro i j x h
    obtain ⟨t,ht⟩ := Target.lift K S j (J.X (i+1)) x h
    exact ⟨t,ht⟩

section
/-! ## Naturality of transgression for operators on the coefficient complex -/

variable (T : ∀ j, S.top (Target.Y K j) ⟶ S.top (Target.Y K j))
    (hT : ∀ j, S.topHom (Target.d K j) ≫ T (j+1) = T j ≫ S.topHom (Target.d K j))

def pointwise : Grid.Operator (J.grid K) where
  f := fun {i j} ↦ Linear.rightComp ℂ (J.X i) (T j)
  r := by
    intro i j x
    change J.X i ⟶ S.top (Target.Y K j) at x
    have he := Category.assoc (J.d i) x (T j)
    cases i <;> cases j
    · exact map_zero (Linear.rightComp ℂ (J.X 1) (T 0))
    all_goals exact he
  u := by
    intro i j x
    change J.X i ⟶ S.top (Target.Y K j) at x
    have he : (x ≫ S.topHom (Target.d K j)) ≫ T (j+1) = (x ≫ T j) ≫ S.topHom (Target.d K j) := by
      rw [Category.assoc,hT,Category.assoc]
    cases i <;> cases j
    · exact map_zero (Linear.rightComp ℂ (J.X 0) (T 1))
    all_goals exact he

theorem r_image (i j : ℕ) (h : i ≠ 0 ∨ j ≠ 0) (x : (J.grid K).V i j) :
    (J.grid K).r x = J.d i ≫ x := by
  cases i <;> cases j <;> first | rfl | simp at h

theorem u_image (i j : ℕ) (h : i ≠ 0 ∨ j ≠ 0) (x : (J.grid K).V i j) :
    (J.grid K).u x = x ≫ S.topHom (Target.d K j) := by
  cases i <;> cases j <;> first | rfl | simp at h
end

end Source
end

end SplitPair
end Upq.Aq

end
