import ClassicalFPP.PairRestrictionAction
import ClassicalFPP.BalancedTensorAdjunction

noncomputable section

open CategoryTheory WithConv
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "j" => tensorQuotient D hD hDfin P hP
local notation "rightAct" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ
local notation "π" => action D hD hDfin hP
local notation "π₀" => action S hS hSfin hQ
local notation "e" => fun t ↦ j (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)
variable (Y : Representations.{u} P)

local notation "Y₀" => Representations.restrictCompact r Y

local notation "L" => NonUnitalAlgHom.lmul ℂ ℋ
local notation "H" => BalancedTensor.intertwiners L (π Y)
local notation "act" => BalancedTensor.homAction rightAct L (π Y)
  (fun a b y ↦ Eq.symm (restrictionRightLinear_left D hD hDfin S hS hSfin r hP hQ b a y))
  (restrictionRightLinear_mul D hD hDfin S hS hSfin r hP hQ)

section RegularAction

variable {A V I : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [AddCommGroup V] [Module ℂ V]

private def regularMap (a : A →ₙₐ[ℂ] Module.End ℂ V) :
    V →ₗ[ℂ] BalancedTensor.intertwiners (NonUnitalAlgHom.lmul ℂ A) a where
  toFun v :=
    ⟨{ toFun := fun k ↦ a k v
       map_add' := fun x y ↦ LinearMap.congr_fun (map_add a x y) v
       map_smul' := fun z x ↦ LinearMap.congr_fun (map_smul a z x) v },
      fun x y ↦ LinearMap.congr_fun (map_mul a x y) v⟩
  map_add' v w := Subtype.ext (LinearMap.ext fun x ↦ map_add (a x) v w)
  map_smul' z v := Subtype.ext (LinearMap.ext fun x ↦ map_smul (a x) z v)

private theorem regularMap_bijective [DecidableEq I] (a : A →ₙₐ[ℂ] Module.End ℂ V)
    (unit : Finset I → A) (hV : ∃ s, ∀ v, a (unit s) v = v)
    (hA : ∀ k, ∃ s, ∀ t, s ⊆ t → k * unit t = k) :
    Function.Bijective (regularMap a) := by
  obtain ⟨s, hs⟩ := hV
  constructor
  · intro v w h
    have he := congrArg (fun f : BalancedTensor.intertwiners (NonUnitalAlgHom.lmul ℂ A) a ↦
      f.val (unit s)) h
    exact (hs v).symm.trans (he.trans (hs w))
  · intro f
    refine ⟨f.val (unit s), Subtype.ext (LinearMap.ext fun k ↦ ?_)⟩
    change a k (f.val (unit s)) = f.val k
    obtain ⟨t, ht⟩ := hA k
    obtain ⟨w, hw⟩ := hA (unit s)
    let p := unit (t ∪ w)
    have hk : k * p = k := ht _ Finset.subset_union_left
    have he : unit s * p = unit s := hw _ Finset.subset_union_right
    have hf (x y : A) : f.val (x * y) = a x (f.val y) := f.property x y
    have hv : f.val (unit s) = f.val p := (congrArg f.val he).symm.trans
      ((hf (unit s) p).trans (hs _))
    exact (congrArg (a k) hv).trans ((hf k p).symm.trans (congrArg f.val hk))

end RegularAction

local notation "reg" => regularMap (π Y)

private theorem regularMap_intertwines (a : ℋ₀) (y : Y.V) :
    act a (reg y) = reg (π₀ Y₀ a y) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro k
  exact restrictionRightLinear_acts D hD hDfin S hS hSfin r hP hQ Y a k y

private theorem exists_common_localUnit [FiniteDimensional ℂ Y.V] :
    ∃ s : Finset ι, ∀ y : Y.V, π Y (e s) y = y := by
  classical
  let b := Module.finBasis ℂ Y.V
  choose t ht using fun i ↦ exists_localUnit_pairAction D hD hDfin hP Y (b i)
  let s := Finset.univ.biUnion t
  refine ⟨s, LinearMap.congr_fun (show π Y (e s) = LinearMap.id from b.ext fun i ↦ ?_)⟩
  exact ht i s (fun i' hi' ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi'⟩)

private theorem exists_common_rightUnit (k : ℋ) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → k * e t = k := by
  obtain ⟨s, hs⟩ := rightEnvelopingQuotient_eq_mul D hD hDfin P hP (1 : U) k
  exact ⟨s, fun t ht ↦ (hs t ht).symm.trans (rightEnvelopingQuotient_one D hD hDfin P hP k)⟩

/-- A regular-Hecke intertwiner into a finite-dimensional module is evaluation on a single vector. -/
def finiteRegularHomEquiv [FiniteDimensional ℂ Y.V] : Y.V ≃ₗ[ℂ] H :=
  LinearEquiv.ofBijective reg (regularMap_bijective (π Y) (fun t ↦ e t)
    (exists_common_localUnit D hD hDfin hP Y) (exists_common_rightUnit D hD hDfin hP))

/-- Under the finite regular-Hom identification, the action from the smaller Hecke algebra
is the action of ordinary compact restriction. -/
theorem finiteRegularHomEquiv_intertwines [FiniteDimensional ℂ Y.V] (a : ℋ₀) (y : Y.V) :
    act a (finiteRegularHomEquiv D hD hDfin hP Y y) =
      finiteRegularHomEquiv D hD hDfin hP Y (π₀ Y₀ a y) :=
  regularMap_intertwines D hD hDfin S hS hSfin r hP hQ Y a y

end ClassicalFPP.PairHecke
