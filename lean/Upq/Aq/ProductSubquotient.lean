import Upq.Aq.FactorQuotient

/-! # A tensor product of subquotients on the block diagonal Levi -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Function
open scoped Classical TensorProduct
namespace Upq.Aq.Blocks.Factors
open Representations
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}
  {W Z : Representations.{0} P.pair} {F : Factors P} {T Y N : F.Modules}

/-- The outer tensor product, characterized by its action on pure tensors. -/
def Product (F : Factors P) (Y : F.Modules) (W : Representations.{0} P.pair) : Prop :=
  ∃ e : F.Tensor Y ≃ₗ[ℂ] W.V, ∀ i, F.Rule Y W (fun v ↦ e (PiTensorProduct.tprod ℂ v)) i

abbrev tensorMap (f : ∀ i, N i ⟶ Y i) : F.Tensor N →ₗ[ℂ] F.Tensor Y :=
  PiTensorProduct.map (fun i ↦ linearMap (f i))

theorem tensorMap_injective {f : ∀ i, N i ⟶ Y i}
    (hf : ∀ i, Injective (linearMap (f i))) : Injective (tensorMap (F := F) f) := by
  choose g hg using fun i ↦ (linearMap (f i)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hf i))
  have h : (PiTensorProduct.map g).comp (tensorMap (F := F) f) = LinearMap.id := by
    rw [tensorMap,← PiTensorProduct.map_comp]
    simp only [hg,PiTensorProduct.map_id]
  exact (show LeftInverse (PiTensorProduct.map g) (tensorMap (F := F) f) from
    fun x ↦ LinearMap.congr_fun h x).injective

theorem Rule.pullback {b : F.Tensor Y →ₗ[ℂ] W.V} {i : Fin I.length}
    (h : F.Rule Y W (fun v ↦ b (PiTensorProduct.tprod ℂ v)) i)
    (f : ∀ j, N j ⟶ Y j) :
    F.Rule N W (fun v ↦ b (tensorMap (F := F) f (PiTensorProduct.tprod ℂ v))) i := by
  intro v a
  simp only [tensorMap,PiTensorProduct.map_tprod]
  have he : (fun j ↦ linearMap (f j) (update v i (F.small N i a (v i)) j)) =
      update (fun j ↦ linearMap (f j) (v j)) i (F.small Y i a (linearMap (f i) (v i))) := by
    rw [← (morphism_intertwines (f i)).1 _ _]
    exact funext (apply_update (fun j ↦ ⇑(linearMap (f j))) v i _)
  rw [he]
  exact h _ _

theorem subquotient (hi : Z.IsIrreducible) (hZ : F.Full T Z)
    (hY : F.Product Y W) (hs : ∀ i, (T i).IsSubquotient (Y i)) : Z.IsSubquotient W := by
  obtain ⟨e,he⟩ := hY
  obtain ⟨f,⟨v,hv⟩,hf⟩ := hZ.multilinear hi.1
  choose N j l hj hl using hs
  let a := e.toLinearMap.comp (tensorMap (F := F) j)
  let b := (PiTensorProduct.lift f).comp (tensorMap (F := F) l)
  refine F.subquotient_of_units a b (e.injective.comp (tensorMap_injective hj)) ?_ hi ?_
  · choose w hw using fun i ↦ hl i (v i)
    refine ⟨PiTensorProduct.tprod ℂ w,?_⟩
    simpa only [b,LinearMap.comp_apply,tensorMap,PiTensorProduct.map_tprod,hw,
      PiTensorProduct.lift.tprod] using hv
  intro i k t
  have ha : F.Rule N W (fun v ↦ a (PiTensorProduct.tprod ℂ v)) i :=
    Rule.pullback (b := e.toLinearMap) (he i) j
  have hb : F.Rule N Z (fun v ↦ b (PiTensorProduct.tprod ℂ v)) i :=
    Rule.pullback (b := PiTensorProduct.lift f) (by
      simpa only [PiTensorProduct.lift.tprod] using! hf i) l
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c w =>
    refine ⟨c • PiTensorProduct.tprod ℂ (update w i (F.small N i k (w i))),?_⟩
    simp only [map_smul,ha w k,hb w k,and_self]
  | add x y hx hy =>
    obtain ⟨s,hs,hs'⟩ := hx
    obtain ⟨t,ht,ht'⟩ := hy
    exact ⟨s+t,by simp only [map_add,hs,hs',ht,ht',and_self]⟩

end Upq.Aq.Blocks.Factors
end
