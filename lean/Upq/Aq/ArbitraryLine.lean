import Upq.RegularLines
import Upq.ReverseExchange

/-! # Varying signed radii in a fixed order of the inducing coordinates -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}
namespace Order

section
open Filter Upq.Specialization

structure Ray (A : Order n) (u v : Weight n) where
  f : ℕ → Weight n
  g : ℕ → Weight n
  aff : Affine f
  aff' : Affine g
  left : f 0 = u
  right : g 0 = v
  total : ∀ k, f k + g k = A.γ
  high : ∀ k, 1 ≤ k → ∀ i, g k i ≤ f k i
  ord : ∀ k, 1 ≤ k → Antitone (fun i ↦ f k (A.σ i) - g k (A.σ i))

theorem ray_exists (he : u+v = A.γ) : Nonempty (A.Ray u v) := by
  let N := ∑ i, |u i - v i|
  have h (i : Fin n) : |u i - v i| ≤ N :=
    single_le_sum (f := fun i ↦ |u i - v i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  have hn : 0 ≤ N := sum_nonneg fun _ _ ↦ abs_nonneg _
  let w (i : Fin n) := ((n:ℤ)-(A.σ.symm i).val)*N
  let f (k : ℕ) (i : Fin n) := u i + k*w i
  let g (k : ℕ) (i : Fin n) := v i - k*w i
  refine ⟨⟨f,g,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p i; simp [f]
  · intro p i; simp [g,sub_eq_add_neg]
  · funext i; simp [f]
  · funext i; simp [g]
  · intro k
    funext i
    simp only [← he,Pi.add_apply,f,g]
    omega
  · intro k hk i
    have h₁ : N ≤ w i := by
      unfold w
      exact le_mul_of_one_le_left hn (by omega)
    have h₂ : w i ≤ k*w i := le_mul_of_one_le_left (hn.trans h₁) (by omega)
    unfold g f
    have := abs_le.mp (h i)
    omega
  · intro k hk i j hij
    rcases hij.eq_or_lt with e|e
    · rw [e]
    have hh : (1:ℤ) ≤ j.val - (i.val:ℤ) := by omega
    have hg : N ≤ w (A.σ i)-w (A.σ j) := by
      simp only [w,symm_apply_apply,← sub_mul]
      exact le_mul_of_one_le_left hn (by omega)
    have hq := hg.trans (le_mul_of_one_le_left (hn.trans hg) (show (1:ℤ) ≤ k by omega))
    rw [mul_sub] at hq
    have := abs_le.mp (h (A.σ i))
    have := abs_le.mp (h (A.σ j))
    simp only [f,g]
    omega

namespace Ray
variable (r : A.Ray u v)
def data (k : ℕ) : Order n := ⟨fun i ↦ pair (r.f k i) (r.g k i),A.σ⟩

theorem angle (k : ℕ) : (r.data k).γ = A.γ := by
  funext i
  exact (pair_γ _ _).trans (congrFun (r.total k) i)

theorem hi {k : ℕ} (hk : 1 ≤ k) : (r.data k).upperEnd = r.f k := by
  funext i
  exact max_eq_left (r.high k hk i)

theorem lo {k : ℕ} (hk : 1 ≤ k) : (r.data k).lowerEnd = r.g k := by
  funext i
  exact min_eq_right (r.high k hk i)

theorem presents (ha : Antitone A.γ) {k : ℕ} (hk : 1 ≤ k) :
    (r.data k).Presents (r.data k).rows := by
  refine ⟨rfl,by rw [r.angle]; exact ha,?_⟩
  intro i j hij
  simp only [Function.comp_apply,ν,Row.radius,Row.diameter,data,pair,max_eq_left (r.high k hk _),
    min_eq_right (r.high k hk _)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast r.ord k hk hij) (by norm_num)

end Ray
end

section
/-! ## Exchange identities for arbitrary diagonal parameters -/

variable {i j : Fin (d+1)} {x : (L.power (d+1)).V}

open Filter Upq.Specialization

theorem affine_regular (A : Order n) {r : ℕ → Weight n} (hr : Affine r) (i : Fin (d+1)) (z : ℝ)
    {y : ℕ → (L.power (d+1)).V} (hy : Specialization.Regular y x) :
    Specialization.Regular (fun k ↦ A.line L (r k) i z (y k)) (A.line L (r 0) i z x) := by
  have h (k : ℕ) := hy.map (A.line L (r k) i z)
  have he := (h 0).add (Specialization.Regular.smul Scalar.param ((h 1).sub (h 0)))
  rw [zero_smul,add_zero] at he
  exact he.congr (Eventually.of_forall fun p ↦ (A.affine_line L hr i z p (y p)).symm)

theorem arbitrary_exchange (ha : Antitone A.γ) (u : Weight n) : A.LinearExchange u := by
  intro d L i j x hl hij hx z w
  obtain ⟨r⟩ := ray_exists (A := A) (u := u) (v := A.γ-u) (by abel)
  let S := L.shuffle (swap i j)
  have h (i j : Fin (d+1)) (z w : ℝ) (x : (L.power (d+1)).V) :=
    A.affine_regular r.aff i z (A.affine_regular r.aff j w (Specialization.Regular.const x))
  have hj := h i j z w x
  have h₁ := (Specialization.Regular.smul (Scalar.const ((z:ℂ)-w)) hj).add (hj.map S)
  have h₂ := (Specialization.Regular.smul (Scalar.const ((z:ℂ)-w)) (h j i w z x)).add
    (h j i w z (S x))
  rw [← r.left]
  apply (h₁.sub h₂).unique
  refine (Specialization.Regular.const 0).congr ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have he := lower_exchange (r.presents ha hk) hl hij (x := x) (by rw [r.angle]; exact hx) z w
  rw [r.hi hk] at he
  exact he.symm

theorem arbitrary_commute (ha : Antitone A.γ) (he : u+v = A.γ) (hl : L.Rational)
    (hne : i ≠ j) (hx : x ∈ (L.power (d+1)).weight A.γ) (z w : ℝ) :
    A.line L u i z (A.reverse.line L v j w x) =
    A.reverse.line L v j w (A.line L u i z x) := by
  obtain ⟨r⟩ := ray_exists he
  have h := A.affine_regular r.aff i z (A.reverse.affine_regular r.aff' j w
    (Specialization.Regular.const x))
  have h' := A.reverse.affine_regular r.aff' j w (A.affine_regular r.aff i z
    (Specialization.Regular.const x))
  rw [r.left,r.right] at h h'
  refine h.unique (h'.congr ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hi := opposite_commute (r.presents ha hk) hl hne (x := x)
    (by rw [r.angle]; exact hx) z w
  rw [r.hi hk,r.lo hk] at hi
  exact hi.symm
end

end Order
end Upq.Angular

end
