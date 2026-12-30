import Upq.ProjectedPassage

/-! # The two induction steps for the projected passage -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable (hm : M.Rational) (hg : u+v = A.γ)
    (ht : AdmissibleTravel A.γ (a+c) (passage u v a c))
include hm hg ht


theorem projected_down (F : L.HeadMap M b) (hb : b = a+c)
    {x : (L.power (d+1)).V} (hx : x ∈ (L.power (d+1)).weight A.γ) :
    A.projected M u v a c (d+1)
      ((F.layer.expand (d+1)).f (A.down (L.power d) u (a+1+d) x)) =
    M.component 0 (A.projected M.defining u v a c d
      (((F.derived hm).layer.expand d).f (L.rebase d x))) := by
  subst b
  let y := (F.layer.expand (d+1)).f x
  have hy := (F.layer.expand (d+1)).weight hx
  have hγ : frontWeight u a + frontWeight v c = frontWeight A.γ (a+c) := by
    rw [← hg]
    funext i
    induction i using Fin.cases <;> simp
  have he := (A.prepend (pair a c) 0).linear_sum (L := M.power d) (x := y)
    (u := frontWeight u a) (v := frontWeight v c) (by rw [hγ]; exact hy) a c d
  rw [← F.layer.expand_peel (F.derived hm).layer (M.K (a+c)) (fun _ ↦ rfl),
    projected_K hm,← he,map_add,projected_up hm hg ht hy,add_zero]
  exact congrArg (A.projected M u v a c (d+1))
    (A.down_into a c (F.layer.expand d) u (a+1+d) x).symm

theorem projected_upper (F : L.LayerMap M b) (hb : b = a+(c+1))
    {x : (L.power (d+1)).V} (hx : x ∈ (L.power (d+1)).weight A.γ) :
    A.projected M u v a (c+1) (d+1)
      ((F.expand (d+1)).f (A.up (L.power d) v (c+1:ℤ) x)) =
    A.projected M u v a c d (((F.lowered hm).expand d).f (L.rebase d x)) := by
  subst b
  have ht' : AdmissibleTravel A.γ (a+(c+1)) (passage u v a (c+1)) := by
    have e : passage u v a (c+1) = fun i ↦ passage u v a c i-1/2 := by
      simpa using passage_add u v a c 1
    rw [e,← add_assoc]
    exact ht.next
  have hy := (F.expand (d+1)).weight hx
  have he := projected_up hm hg ht' hy
  rw [LayerMap.expand_next,A.up_into,map_sub,sub_eq_zero,F.expand_lower hm,
    projected_insert hm ht (by
      have h := ((F.lowered hm).expand d).weight (L.rebase_weight hx)
      rwa [show frontWeight A.γ (a+(c+1)-1) = frontWeight A.γ (a+c) by congr 1; omega] at h)] at he
  exact he

end Order
end Upq.Angular
