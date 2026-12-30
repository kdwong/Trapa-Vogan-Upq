import SharedGK.Modules.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.Extend

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ClassicalFPP

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') (K : HomologicalComplex C c)

local notation "FK" => Functor.obj (F.mapHomologicalComplex c) K

private def mapExtendXIso (i' : ι') :
    ((F.mapHomologicalComplex c').obj (K.extend e)).X i' ≅ ((FK).extend e).X i' :=
  match h : e.r i' with
  | none => (F.map_isZero (K.isZero_extend_X' e i' h)).iso ((FK).isZero_extend_X' e i' h)
  | some _i => F.mapIso (K.extendXIso e (e.f_eq_of_r_eq_some h)) ≪≫
      ((FK).extendXIso e (e.f_eq_of_r_eq_some h)).symm

private theorem mapExtendXIso_inImage {i' : ι'} {i : ι} (h : e.f i = i') :
    mapExtendXIso F e K i' =
      F.mapIso (K.extendXIso e h) ≪≫ ((FK).extendXIso e h).symm := by
  unfold mapExtendXIso
  split
  · next h₀ => rw [e.r_eq_some h] at h₀; cases h₀
  · next j h₁ =>
    have hj : j = i := e.injective_f ((e.f_eq_of_r_eq_some h₁).trans h.symm)
    subst j
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Applying a functor that preserves zero morphisms commutes with extension
by zero along an embedding of complex shapes. -/
def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅ ((FK).extend e) := by
  refine HomologicalComplex.Hom.isoOfComponents (mapExtendXIso F e K) ?_
  intro i' j' _
  rcases (e.r i').eq_none_or_eq_some with hi | ⟨i, hi⟩
  · exact (F.map_isZero (K.isZero_extend_X' e i' hi)).eq_of_src _ _
  rcases (e.r j').eq_none_or_eq_some with hj | ⟨j, hj⟩
  · exact ((FK).isZero_extend_X' e j' hj).eq_of_tgt _ _
  have hi' := e.f_eq_of_r_eq_some hi
  have hj' := e.f_eq_of_r_eq_some hj
  rw [mapExtendXIso_inImage F e K hi', mapExtendXIso_inImage F e K hj',
    extend_d_eq _ _ hi' hj']
  change (F.map (K.extendXIso e hi').hom ≫ ((FK).extendXIso e hi').inv) ≫
        ((FK).extendXIso e hi').hom ≫ (FK).d i j ≫ ((FK).extendXIso e hj').inv =
      F.map ((K.extend e).d i' j') ≫ F.map (K.extendXIso e hj').hom ≫
        ((FK).extendXIso e hj').inv
  rw [K.extend_d_eq e hi' hj']
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  have h := (F.mapIso (K.extendXIso e hj')).inv_hom_id_assoc ((FK).extendXIso e hj').inv
  change F.map (K.extendXIso e hj').inv ≫ F.map (K.extendXIso e hj').hom ≫
    ((FK).extendXIso e hj').inv = ((FK).extendXIso e hj').inv at h
  rw [h]
  rfl

/-- In degrees in the embedded complex, the comparison is induced by the
canonical degreewise identifications with the original complexes. -/
theorem mapExtendIso_hom_f {i' : ι'} {i : ι} (h : e.f i = i') :
    (mapExtendIso F e K).hom.f i' =
      F.map (K.extendXIso e h).hom ≫ ((FK).extendXIso e h).inv := by
  change (mapExtendXIso F e K i').hom = _
  rw [mapExtendXIso_inImage F e K h]
  rfl

end ClassicalFPP
