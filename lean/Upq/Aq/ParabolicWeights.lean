import Upq.Aq.IntegralTangent
import Upq.Aq.FiltrationCharacter

/-! # Integral weights of the diagonal torus of a parabolic -/

noncomputable section
open ClassicalFPP CategoryTheory
open ClassicalFPP.Representations
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {δ : ℤ} {m : ℕ}
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
variable (P : Parabolic G I) (e : α ≃ Fin (p+q))
attribute [local instance] restrictedFinite Parabolic.restrictQ_finite

open TauCeti.Comodule ClassicalFPP.RationalComodule

omit [Fintype α] [DecidableEq α] in
theorem character_of_eigenbasis {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : α → Module.End ℂ V} {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V)
    (w : ι → α → ℤ) (hw : ∀ a i, A a (b i) = (w i a : ℂ) • b i) :
    IsCharacter A (∑ i, AddMonoidAlgebra.single (w i) 1) := by
  intro l
  have ho (i) : operators A l (b i) = evaluate l (w i) • b i := by
    induction l with
    | nil => simp [operators,evaluate]
    | cons a l ih =>
      change (A a.1 + a.2 • LinearMap.id : Module.End ℂ V) (operators A l (b i)) =
        (((w i a.1:ℂ) + a.2) * evaluate l (w i)) • b i
      rw [ih,map_smul,LinearMap.add_apply,hw,LinearMap.smul_apply,LinearMap.id_apply,
        ← add_smul,smul_smul,mul_comm (evaluate _ _)]
  rw [map_sum,LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [moment_single,LinearMap.toMatrix_apply,ho]

theorem laurent_basis {V : Type} [AddCommGroup V] [Module ℂ V]
    {ι : Type} (c : TauCeti.Comodule ℂ (DiagonalLaurentCoordinate ι) V) :
    ∃ (s : Set V) (b : Module.Basis s ℂ V) (w : s → ι → ℤ),
      ∀ j, c.coact (b j) = b j ⊗ₜ[ℂ] diagonalLaurentMonomial (w j) := by
  let t : Set V := {v | ∃ u, c.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial u}
  have ht : Submodule.span ℂ t = ⊤ := by
    let S := Submodule.span ℂ t
    by_contra hn
    have he : S.mkQ ≠ 0 := fun h ↦ hn ((Submodule.ker_mkQ _).symm.trans
      (LinearMap.ker_eq_top.mpr h))
    obtain ⟨u,v,hv,hc⟩ := diagonalLaurent_detects_weight c S.mkQ he
    exact hv ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (show v ∈ t from ⟨u,hc⟩)))
  obtain ⟨s,hs,he,hl⟩ := exists_linearIndependent ℂ t
  let b := Module.Basis.mk hl (by rw [Subtype.range_val,he,ht])
  have hv (j : s) : b j ∈ t := by rw [show b j = j.val from Module.Basis.mk_apply _ _ j]; exact hs j.property
  choose w hw using fun j ↦ (show ∃ u, c.coact (b j) = b j ⊗ₜ[ℂ] diagonalLaurentMonomial u from hv j)
  exact ⟨s,b,w,hw⟩

section

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {Q : GKCoordinates B g} [R : Q.Presentation] {ι : Type}

omit [Fintype α] [DecidableEq α] in
/-- Restriction of the rational compact action to a diagonal torus. -/
theorem torus_basis (Z : Representations.{0} Q) (A : α → g)
    (f : B →ₐc[ℂ] DiagonalLaurentCoordinate ι) (e : α → ι)
    (hf : ∀ a : α, ∃ D, Q.inclusion D = A a ∧ ∀ b : B,
        tangentFunctional B D b = diagonalLaurentExponent (e a) (f b)) :
    ∃ (s : Set Z.V) (b : Module.Basis s ℂ Z.V) (w : s → α → ℤ),
      ∀ a j, Z.action (A a) (b j) = (w j a:ℂ) • b j := by
  let c := corestrictRationalComodule f.toCoalgHom Z.coaction
  obtain ⟨s,b,w,hw⟩ := laurent_basis c
  refine ⟨s,b,fun j ↦ w j ∘ e,?_⟩
  intro a j
  obtain ⟨D,hD,he⟩ := hf a
  rw [← hD,Z.differential]
  have ht := congrArg (LinearMap.tensorComponent (diagonalLaurentExponent (e a))) (hw j)
  change LinearMap.tensorComponent _ (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap
    (Z.coaction.coact (b j))) = _ at ht
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply,LinearMap.tensorComponent_tmul] at ht
  have hd : (diagonalLaurentExponent (e a)).comp f.toCoalgHom.toLinearMap =
      tangentFunctional B D := LinearMap.ext fun u ↦ (he u).symm
  rw [hd,diagonalLaurentMonomial,diagonalLaurentExponent_single,one_mul] at ht
  exact ht

end

attribute [local instance 100] LieRing.ofAssociativeRing

omit [Fintype α] [DecidableEq α] in
theorem coordinate_tangent (a : α) {D} (hD : P.pair.inclusion D = P.diagonal (e a)) :
    P.N.parabolicPair.inclusion D = coordinate P e a := by
  change P.N.parabolicPair.inclusion D = P.into _
  rw [← P.into_inclusion,LieHom.comp_apply,hD]
  apply congrArg P.into
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie (P.diagonal (e a)).val = G.coords.lie (P.lieDiagonal _).val
  rw [P.diagonal_matrix]
  change Matrix.single (e a) (e a) 1 =
    G.coords.lie (G.coords.lie.symm (Matrix.diagonal (Pi.single (e a) 1)))
  rw [G.coords.lie.apply_symm_apply]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.single_apply,Pi.single_apply,eq_comm]
  · rw [Matrix.diagonal_apply_ne _ h,Matrix.single_apply]
    split <;> grind

omit [Fintype α] [DecidableEq α] in
theorem coordinate_unit (i : α) : coordinate P e i = P.into (P.diagonal (e i)) := by
  obtain ⟨_,hf⟩ := P.diagonal_torus
  obtain ⟨D,hd,_⟩ := hf (e i)
  rw [← coordinate_tangent P e i hd,← hd,← P.into_inclusion]
  rfl

omit [Fintype α] [DecidableEq α] in
theorem weights_exist (U : Representations.{0} P.N.parabolicPair) [FiniteDimensional ℂ U.V] :
    ∃ F, Weights P e U F := by
  obtain ⟨f,hf⟩ := P.diagonal_torus
  obtain ⟨s,b,w,hw⟩ := torus_basis U (coordinate P e) f e (by
    intro a
    obtain ⟨D,hD,he⟩ := hf (e a)
    exact ⟨D,coordinate_tangent P e a hD,he⟩)
  have : Finite s := Module.Finite.finite_basis b
  let := Fintype.ofFinite s
  exact ⟨_,character_of_eigenbasis (A := fun i ↦ U.action (coordinate P e i)) b w hw⟩

/-- The weight character of the normalized inducing representation. -/
def inducing (Z : Representations.{0} P.pair) : RingOf α :=
  if h : FiniteDimensional ℂ Z.V then
    let _ : FiniteDimensional ℂ (P.N.normalizedInflationFunctor.obj Z).V := h
    (weights_exist P e (P.N.normalizedInflationFunctor.obj Z)).choose
  else 0

omit [Fintype α] [DecidableEq α] in
theorem inducing_weights (Z : Representations.{0} P.pair) (h : FiniteDimensional ℂ Z.V) :
    Weights P e (P.N.normalizedInflationFunctor.obj Z) (inducing P e Z) := by
  have : FiniteDimensional ℂ (P.N.normalizedInflationFunctor.obj Z).V := h
  rw [inducing,dif_pos h]
  exact (weights_exist P e (P.N.normalizedInflationFunctor.obj Z)).choose_spec

attribute [local instance] parabolicFinite

/-- Restricting the exterior tensor to the parabolic yields a finite
filtration whose quotients have the indicated total weight character. -/
theorem exterior_filtration (Z : Representations.{0} P.pair) (hz : FiniteDimensional ℂ Z.V)
    (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V]
    (hw : IsWedge (finiteDualModule G.algebraic.separates W) δ m) (hd : δ = 1 ∨ δ = -1) :
    ∃ l, ParabolicFiltration P (P.coinduceQ.obj
      (parabolicTensor P (P.N.normalizedInflationFunctor.obj Z) W)) l ∧
      (l.map (inducing P e)).sum = inducing P e Z * exterior δ m := by
  let U := P.N.normalizedInflationFunctor.obj Z
  have : FiniteDimensional ℂ U.V := hz
  obtain ⟨l,hl⟩ := has_levi_filtration P (parabolicTensor P U W)
  have ha := filtered_weights P e _ (inducing_weights P e) hl
  have hb := tensor_weights P e U W (inducing_weights P e Z hz) hw hd
  exact ⟨l,hl.coinduce P,moment_ext fun t ↦ (ha t).trans (hb t).symm⟩

end Upq.Aq.Pf.WeylTensor
end
