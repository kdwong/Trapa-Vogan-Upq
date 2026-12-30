import Upq.MiddleRoute

/-! # Changing the remaining signs and returning to the original radial position -/

noncomputable section
namespace Upq.Angular.Order
variable {n : ℕ} (A : Order n) (x : Row) (j k : Fin (n+1))

def middleWord (l r : List (Fin n)) :=
  r.map (markedFactor j (fun i ↦ x.radius - A.ν i)) ++
  A.labels.reverse.map (markedFactor j (fun i ↦ x.radius + A.ν i)) ++
  A.word.map (Crossing.through j.succAbove) ++
  l.map (markedFactor j (fun i ↦ A.ν i - x.radius))

theorem old_route (p : Signed (n+1)) :
    Route (p ++ A.labels.map (oldSigned j A.ν))
      (p ++ A.labels.map (oldSigned j (-A.ν))) (A.word.map (Crossing.through j.succAbove)) := by
  have h := A.path.through j.succAbove p
  simp only [start,finish,List.map_map] at h
  rw [labels,List.map_map,List.map_map]
  exact h

theorem adjoin_start {l r : List (Fin n)}
    (h : (A.adjoinAt x j k).labels = l.map j.succAbove ++ j :: r.map j.succAbove) :
    (A.adjoinAt x j k).start = l.map (oldSigned j A.ν) ++ (j,x.radius) ::
      r.map (oldSigned j A.ν) ∧
    (A.adjoinAt x j k).finish = l.map (oldSigned j (-A.ν)) ++ (j,-x.radius) ::
      r.map (oldSigned j (-A.ν)) := by
  let B := A.adjoinAt x j k
  have h₁ : B.start = B.labels.map (fun i ↦ (i,B.ν i)) := by rw [labels,List.map_map]; rfl
  have h₂ : B.finish = B.labels.map (fun i ↦ (i,-B.ν i)) := by rw [labels,List.map_map]; rfl
  have he : (fun i ↦ (i,B.ν i)) ∘ j.succAbove = oldSigned j A.ν := by
    funext i
    simp only [Function.comp_apply,B,ν,adjoin_old,oldSigned]
  have hf : (fun i ↦ (i,-B.ν i)) ∘ j.succAbove = oldSigned j (-A.ν) := by
    funext i
    simp only [Function.comp_apply,B,ν,adjoin_old,oldSigned,Pi.neg_apply]
  change B.labels = _ at h
  have ht : B.ν j = x.radius := congrArg Row.radius (A.adjoin_new x j k)
  change B.start = _ ∧ B.finish = _
  rw [h₁,h₂,h,List.map_append,List.map_append,List.map_cons,List.map_cons,ht]
  simp only [List.map_map,he,hf,and_self]

theorem middle_route {l r : List (Fin n)} (hl : A.labels = l ++ r)
    (h : (A.adjoinAt x j k).labels = l.map j.succAbove ++ j :: r.map j.succAbove) :
    Route (A.adjoinAt x j k).start (A.adjoinAt x j k).finish (A.middleWord x j l r) := by
  have ha := Route.marked_past j x.radius A.ν (l.map (oldSigned j A.ν)) [] r
  simp only [List.append_nil,← List.append_assoc,← List.map_append,← hl] at ha
  have hb := Route.turn (A.labels.map (oldSigned j A.ν)) j x.radius (show 0 ≤ x.radius by
    unfold Row.radius Row.diameter
    exact div_nonneg (by exact_mod_cast sub_nonneg.mpr x.valid) (by norm_num))
  have hc := Route.marked_back j (-x.radius) A.ν [] A.labels
  simp only [List.append_nil,sub_neg_eq_add,add_comm (A.ν _) x.radius] at hc
  have hd := A.old_route j [(j,-x.radius)]
  have he := Route.marked_past j (-x.radius) (-A.ν) [] (r.map (oldSigned j (-A.ν))) l
  simp only [List.nil_append,← List.map_append,← hl,Pi.neg_apply,neg_sub_neg] at he
  obtain ⟨hs,hf⟩ := A.adjoin_start x j k h
  rw [hs,hf,middleWord]
  simpa only [List.append_nil] using (((ha.join hb).join hc).join hd).join he

end Upq.Angular.Order
