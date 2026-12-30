import Upq.CutPresent
import Upq.DropPositive

/-! # Signed parameters with the moving label first -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {B C : Order (n+1)} {D : Rows}
variable {x y : Row} {i j k : Fin (n+1)} {r s b : ℤ}
namespace Order

theorem drop_exists {D R : Rows} (ha : C.Presents D) (hb : B.Presents R)
    (hc : C.row j = pair r s) (hd : B.row j = pair r (s-1))
    (he : ∀ i ≠ j, C.row i = B.row i) (hm : C.Movable j s) :
    ∃ S : C.Drop B j, S.v j = s := by
  let u := Function.update C.upperEnd j r
  let v := Function.update C.lowerEnd j s
  have hv : v j = s := Function.update_self _ _ _
  have hu : C.Endpoints u v := by
    intro i
    by_cases hi : i = j
    · subst i
      simp only [u,v,Function.update_self,hc,pair]
      omega
    · exact Or.inl ⟨Function.update_of_ne hi _ _,Function.update_of_ne hi _ _⟩
  have hw : B.Endpoints u (v-box j) := by
    intro i
    by_cases hi : i = j
    · subst i
      simp only [u,v,Function.update_self,hd,pair,Pi.sub_apply,box,if_true]
      omega
    · left
      simp only [u,v,Function.update_of_ne hi,upperEnd,lowerEnd,he i hi,
        Pi.sub_apply,box,if_neg hi,sub_zero,and_self]
  obtain ⟨X⟩ := signed_map ha hu (swap 0 j)
  obtain ⟨Y⟩ := signed_map hb hw (swap 0 j)
  exact ⟨⟨u,v,_,hu,hw,starts_swap C j,by rwa [hv],X,Y⟩,hv⟩

end Order
end Upq.Angular
