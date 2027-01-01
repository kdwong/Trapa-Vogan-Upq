import Upq.GaussianBound

/-! # Conjugation and continuity of Taylor coefficients of the Gaussian -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Upq.Oscillator.Gaussian
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem conjugate {S T : Matrix ι ι ℂ} (hs : S.IsSymm) (ht : T.IsSymm)
    (e : Equiv.Perm ι) (h : ∀ i j, T (e i) (e j) = conj (S i j))
    {k l : ι →₀ ℕ} (he : ∀ i, l (e i) = k i) : conj (moment S k) = moment T l := by
  induction k using WellFounded.induction (measure Finsupp.degree).wf generalizing l with
  | h k ih =>
    by_cases hz : k = 0
    · subst k
      have hl : l = 0 := Finsupp.ext (by intro i; obtain ⟨j,rfl⟩ := e.surjective i; exact he j)
      rw [hl,start,start,map_one]
    obtain ⟨i,hi⟩ := positive_index hz
    let m := k - Finsupp.single i 1
    let n := l - Finsupp.single (e i) 1
    have hd : m.degree + 1 = k.degree := drop_degree k i hi
    have hn (j) : n (e j) = m j := by
      simp [m,n,he,Finsupp.single_apply]
    have hk : m + Finsupp.single i 1 = k := reduce k i hi
    have hl : n + Finsupp.single (e i) 1 = l := reduce l _ (by rw [he]; exact hi)
    rw [← hk,← hl,recurrence _ hs,recurrence _ ht,map_sum]
    refine sum_bijective e e.bijective (by simp) fun j _ ↦ ?_
    rw [h,hn,map_mul,map_mul,map_natCast]
    by_cases hj : m j = 0
    · simp [hj]
    have hd' := drop_degree m j hj
    rw [ih (m - Finsupp.single j 1) (show
      (m - Finsupp.single j 1).degree < k.degree by omega) (l := n - Finsupp.single (e j) 1)
      (fun z ↦ by simp [hn,Finsupp.single_apply])]

theorem continuous_moment {X : Type} [TopologicalSpace X] (S : X → Matrix ι ι ℂ)
    (hs : ∀ x, (S x).IsSymm) (hc : Continuous S) (k : ι →₀ ℕ) :
    Continuous (fun x ↦ moment (S x) k) := by
  induction k using WellFounded.induction (measure Finsupp.degree).wf with
  | h k ih =>
    by_cases hz : k = 0
    · simp only [hz,start]; exact continuous_const
    obtain ⟨i,hi⟩ := positive_index hz
    let m := k - Finsupp.single i 1
    have hd : m.degree + 1 = k.degree := drop_degree k i hi
    have hk : m + Finsupp.single i 1 = k := reduce k i hi
    simp_rw [← hk,recurrence _ (hs _)]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    by_cases hj : m j = 0
    · simp only [hj,Nat.cast_zero,mul_zero,zero_mul]; exact continuous_const
    have hd' := drop_degree m j hj
    exact ((hc.matrix_elem i j).mul continuous_const).mul
      (ih (m - Finsupp.single j 1) (show (m - Finsupp.single j 1).degree < k.degree by omega))

end Upq.Oscillator.Gaussian
end
