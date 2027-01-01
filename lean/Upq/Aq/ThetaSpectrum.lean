import Upq.Aq.ThetaWeights
import Upq.Aq.Arrays

/-! # The infinitesimal character in maximally split coordinates -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Vogan.Data
open Pf
variable {p q : ℕ} (D : Data p q)

private abbrev Row (r s : ℕ) :=
  (Fin (min r s) ⊕ Fin (min r s)) ⊕ Fin (r+s-2*min r s)

private def index (r s : ℕ) : Row r s → Fin (r+s)
  | .inl (.inl i) => ⟨i,by omega⟩
  | .inl (.inr i) => ⟨r+s-1-i.val,by omega⟩
  | .inr i => ⟨min r s + i.val,by omega⟩

private def positions (r s : ℕ) : Row r s ≃ Fin (r+s) :=
  Equiv.ofBijective (index r s) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · rintro ((i|i)|i) ((j|j)|j) h <;>
        simp only [index,Fin.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at h ⊢ <;> first
        | exact Fin.ext (by omega)
        | omega
    simp only [Row,Fintype.card_sum,Fintype.card_fin]
    omega)

theorem factor_spectrum (k : Fin D.length) :
    enum (fun i : Fin (D.r k + D.s k) ↦ D.character ⟨k,i⟩) =
      ((D.datum.block k).signedCoordinateList : Multiset ℝ) := by
  let r := D.r k
  let s := D.s k
  let f (i : Fin (r+s)) := D.character ⟨k,i⟩
  let e := positions r s
  change enum f = _
  rw [← enum_comp e f,enum_sum,enum_sum ((f ∘ e) ∘ Sum.inl),
    UnitaryBlock.signedCoordinateList,← Multiset.coe_add,← Multiset.coe_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [← enum_ofFn]
    apply congrArg enum
    funext i
    change D.character ⟨k,⟨i.val,_⟩⟩ = (D.datum.block k).content + D.t k i/2
    rw [D.content,character]
    have hi : i.val < min (D.r k) (D.s k) := i.isLt
    simp only [radial,dif_pos hi]
    rfl
  · rw [← enum_ofFn]
    apply congrArg enum
    funext i
    change D.character ⟨k,⟨D.r k + D.s k - 1 - i.val,_⟩⟩ =
      (D.datum.block k).content - D.t k i/2
    have hi : i.val < min (D.r k) (D.s k) := i.isLt
    rw [D.content,character,sub_eq_add_neg]
    simp only [radial,dif_neg (show ¬ D.r k + D.s k - 1 - i.val < min (D.r k) (D.s k)
      from by omega),show D.r k + D.s k - 1 - (D.r k + D.s k - 1 - i.val) = i.val
        from by omega,dif_pos hi]
    rfl
  have hu : (f ∘ e) ∘ Sum.inr =
      fun _ : Fin (r+s-2*min r s) ↦ D.lambda k := by
    funext i
    change D.character ⟨k,⟨min (D.r k) (D.s k) + i.val,_⟩⟩ = D.lambda k
    have hi : i.val < D.r k + D.s k - 2 * min (D.r k) (D.s k) := i.isLt
    rw [character]
    simp only [radial,dif_neg (show ¬ min (D.r k) (D.s k) + i.val < min (D.r k) (D.s k)
      from by omega),dif_neg (show ¬ D.r k + D.s k - 1 - (min (D.r k) (D.s k) + i.val)
        < min (D.r k) (D.s k) from by omega),add_zero]
  rw [hu,D.content,enum,Multiset.map_const',card_val,card_univ,Fintype.card_fin]
  rfl

theorem spectrum (e : Fin (p+q) ≃ D.Index) :
    (List.ofFn (D.character ∘ e)).Perm D.datum.signedCoordinateList := by
  rw [← Multiset.coe_eq_coe,← enum_ofFn,enum_comp,UnitaryBlockDatum.signedCoordinateList]
  rw [← Multiset.coe_bind,← Fin.univ_val_map,Multiset.bind_map,enum]
  change (univ.val.bind fun k : Fin D.length ↦
    univ.val.map (Sigma.mk (β := fun i ↦ Fin (D.r i + D.s i)) k)).map _ = _
  simp only [Multiset.map_bind,Multiset.map_map]
  exact congrArg (fun f ↦ Multiset.bind univ.val f) (funext D.factor_spectrum)

end Upq.Aq.Vogan.Data
end
