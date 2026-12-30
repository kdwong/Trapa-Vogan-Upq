import Upq.VolumeProduct
import TauCeti.Data.Fin.Basic

/-! # Moving the final position of the alternating product to the front -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

def others (A : Order n) (L : Space n) (z : ℝ) (d : ℕ) :=
  (List.ofFn (fun i : Fin d ↦ A.position L i.succ (z-i.val))).prod

theorem permute_positions (A : Order n) (L : Space n) (σ : Perm (Fin (d+1)))
    (f : Fin (d+1) → ℝ) (x : (L.power (d+1)).V) :
    L.shuffle σ ((List.ofFn (fun i ↦ A.position L i (f i))).prod x) =
    (List.ofFn (fun i ↦ A.position L (σ i) (f i))).prod (L.shuffle σ x) :=
  map_prod_apply _ (fun i ↦ A.position_shuffle L σ i (f i)) x

theorem rotate_fused (A : Order n) (L : Space n) (z : ℝ) (x : (L.power (d+1)).V) :
    L.shuffle (finRotate (d+1)) (A.fused L z (-1) (d+1) x) =
    A.others L z d (A.P (L.power d) (z-d) (L.shuffle (finRotate (d+1)) x)) := by
  rw [fused,permute_positions,List.ofFn_succ',List.concat_eq_append,List.prod_append,
    List.prod_singleton,Module.End.mul_apply,finRotate_last,position_first]
  simp only [others,Fin.finRotate_castSucc,Fin.val_castSucc,Fin.val_last,neg_one_mul,← sub_eq_add_neg]

theorem rotated_volume {A : Order (n+1)} {L : Space (n+1)}
    {x : (L.power (n+1)).V} (ha : A.Presents D) (hl : L.Rational) (z : ℝ)
    (hx : x ∈ (L.power (n+1)).weight A.γ) (hs : L.Signed (d := n+1) (-1) x) :
    A.others L z n (A.P (L.power n) (z-n) x) = (A.delta z:ℂ) • x := by
  let σ := finRotate (n+1)
  have h₁ : L.Signed (d := n+1) (-1) (L.shuffle σ⁻¹ x) := by
    rw [hs.permuted]
    exact hs.scale _
  have he := A.rotate_fused L z (L.shuffle σ⁻¹ x)
  rw [fused_volume ha hl z (L.shuffle_weight _ hx) h₁,map_smul] at he
  have h₂ : L.shuffle (finRotate (n+1)) (L.shuffle σ⁻¹ x) = x := by
    rw [shuffle_product,show finRotate (n+1) * σ⁻¹ = 1 from mul_inv_cancel σ,shuffle_one]
  rw [h₂] at he
  exact he.symm

end Order
end Upq.Angular
