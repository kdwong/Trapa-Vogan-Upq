import Upq.MiddlePassage

/-! # The opposition form after moving a marked row to the first radial position -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {x : Row} {j k : Fin (n+1)} {D : Rows}
  {M : Space (n+1)} {l r : List (Fin n)}

theorem middle_regular (ha : A.Presents D) (j : Fin (n+1))
    (hle : ∀ i ∈ l, x.radius ≤ A.ν i) (hre : ∀ i ∈ r, A.ν i ≤ x.radius) :
    ∀ c ∈ A.middleWord x j l r, c.i ≠ c.j ∧ 0 ≤ c.x := by
  have hx : 0 ≤ x.radius := by
    unfold Row.radius Row.diameter
    exact div_nonneg (by exact_mod_cast sub_nonneg.mpr x.valid) (by norm_num)
  intro c hc
  simp only [middleWord,List.mem_append,List.mem_map] at hc
  rcases hc with ((⟨i,hi,rfl⟩|⟨i,_,rfl⟩)|⟨c,hc,rfl⟩)|⟨i,hi,rfl⟩
  · exact ⟨(j.succAbove_ne i).symm,sub_nonneg.mpr (hre i hi)⟩
  · exact ⟨(j.succAbove_ne i).symm,add_nonneg hx (A.nonnegative i)⟩
  · obtain ⟨hne,ht⟩ := A.regular ha c hc
    exact ⟨Fin.succAbove_right_injective.ne hne,ht⟩
  · exact ⟨(j.succAbove_ne i).symm,sub_nonneg.mpr (hle i hi)⟩

def roundTrip (A : Order n) (x : Row) (j k : Fin (n+1)) (M : Space (n+1)) :=
  M.along (A.adjoinAt x j k).γ j (fun i ↦ x.radius + A.ν i) A.labels.reverse *
  M.along (A.adjoinAt x j k).γ j (fun i ↦ x.radius - A.ν i) A.labels

/-- Congruence with the actual compact form, valid on the whole weight space. -/
theorem middle_opposition (ha : A.Presents D) (hb : (A.adjoinAt x j k).Presents (x ::ₘ D))
    (hm : M.Rational)
    (ht : ∀ i, 0 < x.radius - A.ν i +
      (1+(Space.diff (A.adjoinAt x j k).γ j (j.succAbove i):ℝ)/2)) :
    ∃ F : Module.End ℂ M.V,
      (∀ v ∈ M.weight (A.adjoinAt x j k).γ, F v ∈ M.weight (A.adjoinAt x j k).γ) ∧
      ∀ v ∈ M.weight (A.adjoinAt x j k).γ, ∀ w ∈ M.weight (A.adjoinAt x j k).γ,
        ⟪A.H (M.omitAt j) (A.roundTrip x j k M v),w⟫_ℂ =
        ⟪(A.adjoinAt x j k).H M (F v),F w⟫_ℂ := by
  obtain ⟨l,r,hl,ho,hle,hre⟩ := middle_order hb
  let B := A.adjoinAt x j k
  let t := fun i ↦ x.radius - A.ν i
  let F := M.along B.γ j t l
  have hs : ∀ v ∈ M.weight B.γ, F v ∈ M.weight B.γ := fun _ ↦ Space.along_weight hm _ _
  refine ⟨F,hs,fun v hv w hw ↦ ?_⟩
  rw [← route_form hb (A.middle_route x j k hl ho) (middle_regular ha j hle hre)
    hm (hs v hv) (hs w hw),middleWord,Space.product_append,Space.product_append,
    Space.product_append,product_old_at,← A.operator_eq (M.omitAt j) A.word]
  have ht' : (fun i ↦ A.ν i - x.radius) = -t := funext fun _ ↦ (neg_sub _ _).symm
  rw [ht',Module.End.mul_apply]
  change _ = ⟪M.along B.γ j (-t) l _,F w⟫_ℂ
  rw [Space.along_pair,Space.along_inverse hm (fun i hi ↦ sub_nonpos.mpr (hle i hi)) ht hw]
  rw [roundTrip,Module.End.mul_apply]
  rw [show M.along (A.adjoinAt x j k).γ j t A.labels =
      M.along B.γ j t r * F by rw [hl,Space.along_append]]
  rfl

end Upq.Angular.Order
