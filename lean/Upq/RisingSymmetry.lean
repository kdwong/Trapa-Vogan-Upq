import Upq.LinearExchange
import Upq.FusedSymmetry
import Upq.LineList

/-! # Linear products preserve symmetric tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

theorem LinearExchange.pair (he : A.LinearExchange u) (hl : L.Rational)
    (hij : i.val+1 = j.val) (hx : x ∈ (L.power (d+1)).weight A.γ)
    (hs : L.shuffle (swap i j) x = x) (z : ℝ) :
    L.shuffle (swap i j) (A.line L u i (z+i.val) (A.line L u j (z+j.val) x)) =
    A.line L u i (z+i.val) (A.line L u j (z+j.val) x) := by
  have h := he hl (show i ≠ j by omega) hx (z+i.val) (z+j.val)
  have e : ((↑(z+i.val:ℝ):ℂ) - ↑(z+j.val:ℝ)) = -1 := by rw [← hij]; push_cast; ring
  rw [Angular.difference,e,hs,neg_one_smul,neg_one_smul,neg_add_cancel,sub_zero] at h
  exact (neg_add_eq_zero.mp h).symm

/-- The two signs use the same adjacent-transposition argument on the weight space. -/
theorem signed_lines {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hl : L.Rational)
    (hx : x ∈ (L.power (d+1)).weight A.γ) (hs : L.Signed (d := d+1) ε x)
    (t : Fin (d+1) → ℝ)
    (hp : ∀ i j : Fin (d+1), i.val+1 = j.val → ∀ y ∈ (L.power (d+1)).weight A.γ,
      (ε:ℂ) • L.shuffle (swap i j) y = y →
      (ε:ℂ) • L.shuffle (swap i j) (A.line L u i (t i) (A.line L u j (t j) y)) =
        A.line L u i (t i) (A.line L u j (t j) y)) :
    L.Signed (d := d+1) ε (A.lines L u t x) := by
  let v : (L.power (d+1)).weight A.γ := ⟨_,A.lines_weight L u hl t hx⟩
  suffices h : ∀ i j : Fin (d+1), i.val+1 = j.val → L.signedSwap A.γ ε i j v = v from
    fun i j hij ↦ congrArg Subtype.val ((L.signed_permutations _ hε).fixed h i j hij)
  intro i j he
  obtain ⟨s,r,h,hi,hj,hi',hj',hij⟩ := Hermitian.Fusion.split_adjacent_disjoint he
  apply Subtype.ext
  change (ε:ℂ) • L.shuffle (swap i j) (A.lines L u t x) = A.lines L u t x
  have hh : A.lines L u t x = A.sublines L u t (s ++ i :: j :: r) x := by
    rw [← h,lines,List.ofFn_eq_map]
    rfl
  rw [hh,sublines_append,A.sublines_swap L u hi hj,sublines_apply,sublines_apply,← map_smul]
  exact congrArg (A.sublines L u t s) (hp i j he _ (A.sublines_weight L u t r hl hx)
    (by rw [A.sublines_swap L u hi' hj',← map_smul,hs i j hij]))

theorem LinearExchange.symmetric (he : A.LinearExchange u) (hl : L.Rational)
    {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ) (hs : L.Signed (d := d) 1 x)
    (z : ℝ) : L.Signed (d := d) 1 (A.rising L u z d x) := by
  cases d with
  | zero => exact hs
  | succ d =>
    refine signed_lines (u := u) (.inl rfl) hl hx hs (fun i ↦ z+i.val) ?_
    intro i j hij y hy h
    simp only [Complex.ofReal_one,one_smul] at h ⊢
    exact he.pair hl hij hy h z

end Order
end Upq.Angular
