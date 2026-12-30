import Upq.ReverseExchange
import Upq.LineParameters

/-! # Reversal of a triangular product between symmetric tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}

theorem sublines_adjoint (A : Order n) (hl : L.Rational) (u : Weight n)
    (s : Fin (d+1) → ℝ) (l : List (Fin (d+1))) (x y : (L.power (d+1)).V) :
    ⟪A.sublines L u s l x,y⟫_ℂ =
    ⟪x,A.reverse.sublines L u s l.reverse y⟫_ℂ := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    rw [sublines_apply,line_adjoint hl,ih,List.reverse_cons,sublines_append,
      sublines_apply]
    rfl

theorem sublines_map (A : Order n) (L : Space n) (u : Weight n) (s : Fin (d+1) → ℝ)
    (σ : Perm (Fin (d+1))) (l : List (Fin (d+1))) (x : (L.power (d+1)).V) :
    A.sublines L u s (l.map σ) (L.shuffle σ x) =
    L.shuffle σ (A.sublines L u (s ∘ σ) l x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,sublines_apply,ih,sublines_apply,line_shuffle]
    rfl

/-- Reversing the factors does not change the pairing on tensors
with the same symmetry under transpositions. -/
theorem reversed_inner_signed (A : Order n) (u : Weight n) (s : Fin (d+1) → ℝ)
    {x y : (L.power (d+1)).V} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hx : L.Signed (d := d+1) ε x) (hy : L.Signed (d := d+1) ε y) :
    ⟪x,A.sublines L u s (List.finRange (d+1)).reverse y⟫_ℂ = ⟪x,A.lines L u s y⟫_ℂ := by
  have hf (i j : Fin (d+1)) (hij : i ≠ j) (v : (L.power (d+1)).V) :
      (ε:ℂ) • ⟪x,L.shuffle (swap i j) v⟫_ℂ = ⟪x,v⟫_ℂ := by
    simpa only [inner_smul_left,Complex.conj_ofReal,L.shuffle_adjoint,swap_inv,smul_eq_mul] using
      congrArg (fun z ↦ ⟪z,v⟫_ℂ) (hx i j hij)
  have he := A.lines_permute_of_scalar L u (innerₛₗ ℂ x) (c := ε) hf hy s Fin.revPerm
  have hinv (F : Module.End ℂ (L.power (d+1)).V) (σ : Perm (Fin (d+1))) :
      ⟪L.shuffle σ x,F (L.shuffle σ y)⟫_ℂ = ⟪x,F y⟫_ℂ := by
    suffices h : ∀ (τ : Perm (Fin (d+1))) (i j : Fin (d+1)), i.val+1 = j.val →
        ⟪L.shuffle τ x,F (L.shuffle τ y)⟫_ℂ =
        ⟪L.shuffle (τ * swap i j) x,F (L.shuffle (τ * swap i j) y)⟫_ℂ by
      simpa only [L.shuffle_one] using
        adjacent_swaps (fun τ ↦ ⟪L.shuffle τ x,F (L.shuffle τ y)⟫_ℂ) h σ
    intro τ i j hij
    rw [← L.shuffle_product,← L.shuffle_product]
    have h := congrArg₂ (fun v w ↦ ⟪L.shuffle τ v,F (L.shuffle τ w)⟫_ℂ)
      (hx i j (by omega)).symm (hy i j (by omega)).symm
    rcases hε with rfl|rfl <;> simpa using h
  rw [show (List.finRange (d+1)).reverse = (List.finRange _).map Fin.revPerm from
    List.finRange_reverse,← hinv _ Fin.revPerm,A.sublines_map,L.shuffle_inner]
  simpa only [lines,sublines,List.ofFn_eq_map] using! he

theorem reversed_inner (A : Order n) (u : Weight n) (s : Fin (d+1) → ℝ)
    {x y : (L.power (d+1)).V} (hx : L.Signed (d := d+1) 1 x)
    (hy : L.Signed (d := d+1) 1 y) :
    ⟪x,A.sublines L u s (List.finRange (d+1)).reverse y⟫_ℂ = ⟪x,A.lines L u s y⟫_ℂ :=
  A.reversed_inner_signed u s (.inl rfl) hx hy

end Order
end Upq.Angular
