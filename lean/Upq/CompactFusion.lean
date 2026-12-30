import Upq.FamilyExchange
import Upq.FamilyForm
import Upq.FusionHermitian

/-! # The compact operators satisfy all the hypotheses of Lemma 7.4 -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {A : Order n} {L : Space n} {D : Rows} {a : ℤ} {ε : ℝ}
namespace Order
open Hermitian
variable (hl : L.Rational) {i j k : Fin (d+1)}

theorem fusion (ha : A.Presents D) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D a) (he : ε = 1 ∨ ε = -1) (d : ℕ) :
    Fusion (A.restricted (hl.power (d+1))) (L.signedSwap A.γ ε) (A.family hl a ε) :=
  ⟨L.signed_permutations _ he,(hp A ha _ (hl.power _)).psd ha (hl.power _),
    signed_symmetric hl ha _,family_symmetric hl ha _ _,family_positive hl ha hb _,
    A.family_continuous hl _ _,A.family_regular hl _ he,
    fun _ _ _ t x ↦ family_action hl a ε t x,fun _ _ hi ↦ family_exchange hl ha a he hi⟩

def fused (A : Order n) (L : Space n) (z ε : ℝ) :
    (d : ℕ) → Module.End ℂ (L.power d).V
  | 0 => 1
  | d+1 => (List.ofFn (fun i : Fin (d+1) ↦ A.position L i (z+ε*i.val))).prod

theorem products_val (A : Order n) (a : ℤ) (ε : ℝ) (x : (L.power (d+1)).weight A.γ) :
    (Fusion.products (A.family hl a ε) x).val = A.fused L a ε (d+1) x.val := by
  rw [Fusion.products,fused]
  exact map_prod_apply Subtype.val (fun _ _ ↦ rfl) _

end Order
end Upq.Angular
