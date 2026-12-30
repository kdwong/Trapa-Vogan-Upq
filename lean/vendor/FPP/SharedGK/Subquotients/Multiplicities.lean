import SharedGK.Modules.Basic
import ClassicalFPP.RationalComoduleExact

/-! Multiplicity spaces and lifting against finite-dimensional rational sources. -/

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {A U V W : Type*} [CommRing A] [Bialgebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [TauCeti.Comodule ℂ A U] [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A W]

local notation "Hom" => TauCeti.Comodule.Hom ℂ A

/-- Evaluation of rational intertwining maps. -/
def evaluation : Hom U V ⊗[ℂ] U →ₗ[ℂ] V :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun f u ↦ f u)
    (by intros; rfl) (by intros; rfl)
    (fun f ↦ map_add f) (fun c f ↦ map_smul f c)

@[simp] theorem evaluation_tmul (f : Hom U V) (u : U) :
    evaluation (f ⊗ₜ[ℂ] u) = f u := by
  simp [evaluation]

/-- The image of evaluation is the sum of the images of individual intertwiners. -/
theorem range_evaluation :
    LinearMap.range (evaluation (A := A) (U := U) (V := V)) =
      ⨆ f : Hom U V, LinearMap.range f.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f u =>
      rw [evaluation_tmul]
      exact (le_iSup (fun g : Hom U V ↦ LinearMap.range g.toLinearMap) f)
        ⟨u, rfl⟩
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · refine iSup_le fun f ↦ ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨f ⊗ₜ[ℂ] u, evaluation_tmul f u⟩

/-- A map into the middle term factors through the rational kernel
if and only if its composite with the next map is zero. -/
theorem factorsThroughKernel_iff (q : Hom V W) (f : Hom U V) :
    (∃ g : Hom U (kernel q), (kernel q).subtype.comp g = f) ↔ q.comp f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    apply TauCeti.Comodule.Hom.ext
    intro u
    exact (g u).property
  · intro h
    have hf (u : U) : f u ∈ kernel q := by
      change q (f u) = 0
      exact DFunLike.congr_fun h u
    exact ⟨f.codRestrict (kernel q) hf,
      TauCeti.Comodule.Hom.subtype_comp_codRestrict f (kernel q) hf⟩

/-- Inclusion of the rational kernel induces an injection on multiplicity spaces. -/
theorem kernel_postcomp_injective (q : Hom V W) :
    Function.Injective (fun f : Hom U (kernel q) ↦ (kernel q).subtype.comp f) := by
  intro f g h
  apply TauCeti.Comodule.Hom.ext
  intro u
  exact Subtype.ext (DFunLike.congr_fun h u)

/-- A rational splitting gives surjectivity on every multiplicity space. -/
theorem postcomp_surjective_of_section (q : Hom V W) (s : Hom W V)
    (hs : q.comp s = TauCeti.Comodule.Hom.id ℂ A W) :
    Function.Surjective (fun f : Hom U V ↦ q.comp f) := by
  intro f
  refine ⟨s.comp f, TauCeti.Comodule.Hom.ext fun u ↦ ?_⟩
  exact DFunLike.congr_fun hs (f u)


/-- It suffices to split the restriction of a surjection to each finite-dimensional
rational submodule over its image. A finite set of lifts of a basis is contained
in one such submodule. -/
theorem postcomp_surjective_of_finite_splittings [FiniteDimensional ℂ U]
    (q : Hom V W) (hq : Function.Surjective q)
    (hsplit : ∀ S : TauCeti.Subcomodule ℂ A V, Module.Finite ℂ S.toSubmodule →
      let p := q.comp S.subtype
      ∃ s : Hom p.range S, ∀ w, p (s w) = (w : W)) :
    Function.Surjective (fun f : Hom U V ↦ q.comp f) := by
  classical
  intro f
  let b := Module.finBasis ℂ U
  choose v hv using fun j ↦ hq (f (b j))
  obtain ⟨S, hS, hmem⟩ :=
    TauCeti.Subcomodule.exists_finite_subcomodule_of_setFinite (R := ℂ) (C := A)
      (Set.finite_range v)
  let p := q.comp S.subtype
  have hb (j) : f (b j) ∈ p.range :=
    TauCeti.Comodule.Hom.mem_range.mpr ⟨⟨v j, hmem (Set.mem_range_self j)⟩, hv j⟩
  have hf (u : U) : f u ∈ p.range := by
    change f u ∈ p.range.toSubmodule
    have hsum : f u = ∑ j, b.repr u j • f (b j) := by
      calc
        f u = f (∑ j, b.repr u j • b j) := congrArg f (b.sum_repr u).symm
        _ = _ := by
          change f.toLinearMap (∑ j, b.repr u j • b j) = _
          simp only [map_sum, map_smul, TauCeti.Comodule.Hom.coe_toLinearMap]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hb j)
  let g := f.codRestrict p.range hf
  obtain ⟨s, hs⟩ := hsplit S hS
  refine ⟨S.subtype.comp (s.comp g), TauCeti.Comodule.Hom.ext fun u ↦ ?_⟩
  exact hs (g u)

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalComodule

universe u

/-- An algebraic group is linearly reductive if surjections between its
finite-dimensional rational representations admit rational sections. -/
def IsLinearlyReductive (A : Type*) [CommRing A] [Bialgebra ℂ A] : Prop :=
  ∀ (V W : Type u) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A W] [FiniteDimensional ℂ V]
    (q : TauCeti.Comodule.Hom ℂ A V W), Function.Surjective q →
      ∃ s : TauCeti.Comodule.Hom ℂ A W V, ∀ w, q (s w) = w

variable {A U : Type*} {V W : Type u} [CommRing A] [Bialgebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [TauCeti.Comodule ℂ A U] [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A W]

local notation "Hom" => TauCeti.Comodule.Hom ℂ A

/-- Postcomposition as a linear map of rational multiplicity spaces. -/
def postcompose (q : Hom V W) : Hom U V →ₗ[ℂ] Hom U W where
  toFun f := q.comp f
  map_add' f g := TauCeti.Comodule.Hom.comp_add q f g
  map_smul' c f := TauCeti.Comodule.Hom.comp_smul c q f

theorem postcompose_injective (q : Hom V W) (hq : Function.Injective q) :
    Function.Injective (postcompose (U := U) q) := by
  intro f g h
  exact TauCeti.Comodule.Hom.ext fun u ↦ hq (DFunLike.congr_fun h u)

theorem postcompose_surjective [FiniteDimensional ℂ U] (hA : IsLinearlyReductive.{u} A)
    (q : Hom V W) (hq : Function.Surjective q) :
    Function.Surjective (postcompose (U := U) q) := by
  apply postcomp_surjective_of_finite_splittings q hq
  intro S hS
  let p := q.comp S.subtype
  let p' := p.codRestrict p.range p.mem_range_self
  let _ : Module.Finite ℂ S := hS
  have hp' : Function.Surjective p' := by
    intro x
    obtain ⟨v, hv⟩ := TauCeti.Comodule.Hom.mem_range.mp x.property
    exact ⟨v, Subtype.ext hv⟩
  obtain ⟨s, hs⟩ := hA _ _ p' hp'
  exact ⟨s, fun x ↦ congrArg Subtype.val (hs x)⟩

end ClassicalFPP.RationalComodule
