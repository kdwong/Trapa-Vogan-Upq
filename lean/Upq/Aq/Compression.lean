import Upq.Aq.ArbitraryLine
import Upq.SignedMap
import Upq.FusedFactors
import Upq.ReverseLines
import Upq.AdjacentProduct
import Upq.AdjacentSwaps
import Upq.VolumeTriangle

/-! # Factorization of an exterior product in any signed inducing order -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space

section
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}
namespace Order
variable {i j : Fin (d+1)} {x : (L.power (d+1)).V}

variable {σ : Perm (Fin n)}

theorem commute_tail (ha : Antitone A.γ) (he : u+v = A.γ) (hl : L.Rational)
    {l : List (Fin (d+1))} (hi : i ∉ l) (hx : x ∈ (L.power (d+1)).weight A.γ)
    (z : ℝ) (t : Fin (d+1) → ℝ) :
    A.reverse.line L v i z (A.sublines L u t l x) =
    A.sublines L u t l (A.reverse.line L v i z x) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.mem_cons,not_or] at hi
    rw [sublines_apply,sublines_apply,← arbitrary_commute ha he hl (Ne.symm hi.1)
      (A.sublines_weight L u t l hl hx),ih hi.2]

namespace SignedMap
variable (X : A.SignedMap σ u v)
include X

theorem place (hl : L.Rational) (i : Fin (d+1)) (z : ℝ)
    (hx : x ∈ (L.power (d+1)).weight A.γ) :
    X.f (L.power (d+1)) (A.position L i z x) =
    (A.reorder σ).line L u i z ((A.reorder σ).reverse.line L v i z
      (X.f (L.power (d+1)) x)) := by
  have hn := X.natural (hl.power _) (hl.power _) _ (L.shuffle_equiv (swap 0 i))
  rw [position_apply,hn,line_apply,line_apply,shuffle_product,swap_mul_self,shuffle_one,
    reverse_down]
  conv_rhs => rw [← hn]
  exact congrArg (L.shuffle (swap 0 i)) (X.polynomial (hl.power d) _ (L.shuffle_weight (swap 0 i) hx) z)

theorem subproduct (ha : A.Presents D) (he : A.Endpoints u v) (hl : L.Rational)
    {l : List (Fin (d+1))} (hn : l.Nodup)
    (hx : x ∈ (L.power (d+1)).weight A.γ) (t : Fin (d+1) → ℝ) :
    X.f (L.power (d+1)) ((l.map fun k ↦ A.position L k (t k)).prod x) =
      (A.reorder σ).sublines L u t l
        ((A.reorder σ).reverse.sublines L v t l (X.f (L.power (d+1)) x)) := by
  have hw (j : List (Fin (d+1))) :
      (j.map fun k ↦ A.position L k (t k)).prod x ∈ (L.power (d+1)).weight A.γ := by
    induction j with
    | nil => exact hx
    | cons k l ih =>
      rw [List.map_cons,List.prod_cons,Module.End.mul_apply]
      exact A.position_weight hl _ _ ih
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.nodup_cons] at hn
    have hv := (A.reorder σ).reverse.sublines_weight L v t l hl (X.weight (hl.power _) _ hx)
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,X.place hl _ _ (hw l),ih hn.2,
      commute_tail (A := A.reorder σ) (u := u) ha.2.1 he.sum hl hn.1 hv,
      sublines_apply,sublines_apply]

theorem exterior (ha : A.Presents D) (he : A.Endpoints u v) (hl : L.Rational)
    {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ) (z : ℝ) :
    X.f (L.power d) (A.fused L z (-1) d x) =
      (A.reorder σ).lines L u (fun i : Fin d ↦ z-i.val)
        ((A.reorder σ).reverse.lines L v (fun i : Fin d ↦ z-i.val) (X.f (L.power d) x)) := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [fused,lines,List.ofFn_eq_map,neg_one_mul,← sub_eq_add_neg]
    exact X.subproduct ha he hl (List.nodup_finRange _) hx _

end SignedMap
end Order
end

section
/-! ## The order of the scalar arguments between alternating tensors -/

variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable (A L u)

theorem alt_reversed_inner {x y : (L.power (d+1)).V}
    (ha : L.Signed (d := d+1) (-1) x) (hb : L.Signed (d := d+1) (-1) y)
    (s : Fin (d+1) → ℝ) :
    ⟪x,A.sublines L u s (List.finRange (d+1)).reverse y⟫_ℂ = ⟪x,A.lines L u s y⟫_ℂ := by
  exact A.reversed_inner_signed u s (.inr rfl) ha hb

end Order
end

section
/-! ## Compression to the highest weight space

Put the inducing coordinates in reversed angular order. The two
triangles then give two products in angular order on the same highest
vector. This permits a direct diagonal computation. -/

variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}
namespace Order
variable {i j : Fin (d+1)} {x : (L.power (d+1)).V}


theorem alt_adjoint (hl : L.Rational) (A : Order n) (u : Weight n)
    {x y : (L.power d).V} (hx : L.Signed (d := d) (-1) x)
    (hy : L.Signed (d := d) (-1) y) (s : Fin d → ℝ) :
    ⟪x,A.lines L u s y⟫_ℂ = ⟪A.reverse.lines L u s x,y⟫_ℂ := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [← inner_conj_symm,← inner_conj_symm _ y]
    congr 1
    rw [show A.lines L u s = A.sublines L u s (List.finRange _) by
      simp only [lines,sublines,List.ofFn_eq_map]]
    rw [A.sublines_adjoint hl,A.reverse.alt_reversed_inner L u hy hx]

def angularOrder (A : Order n) : Order n := A.reorder 1

theorem compression (ha : A.Presents D) (he : A.Endpoints u v) (hl : L.Rational)
    {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ)
    (hs : L.Signed (d := d) (-1) x)
    (hk : ∀ i j, i < j → (L.power d).E i j x = 0) (z : ℝ) :
    ⟪x,A.fused L z (-1) d x⟫_ℂ =
      ⟪A.angularOrder.lines L u (fun i : Fin d ↦ z-i.val) x,
        A.angularOrder.lines L v (fun i : Fin d ↦ z-i.val) x⟫_ℂ := by
  obtain ⟨X⟩ := signed_map ha he Fin.revPerm
  have hb : (A.reorder Fin.revPerm).reverse = A.angularOrder := by
    have eq : (Fin.revPerm (n := n)) * Fin.revPerm = 1 := by ext; simp
    simp [reverse,reorder,angularOrder,eq]
  have hq : A.angularOrder.LinearExchange v := arbitrary_exchange (A := A.angularOrder) ha.2.1 v
  have hy := hq.alternating hl hx hs z
  rw [← X.projection (hl.power d) _ hx hk,X.exterior ha he hl hx z,
    X.fixes (hl.power d) _ hx hk,hb,alt_adjoint hl _ _ hs hy,hb]

end Order
end

end Upq.Angular

end
