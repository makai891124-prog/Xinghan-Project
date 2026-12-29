import FifteenCensusDigits

/-!
直到第一次亮为止，任意长的边序都可以删去无用的边。原表上每一问之后仍全灭的人，在新表的某个统一时刻恰是同一批人。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}

open Prior

def SamePrefixes (T L l : List Border) :=
  ∀ n,∃ k,∀ F : Paint,Silent F T → (Silent F (L.take n) ↔ Silent F (l.take k))

theorem trim_aux (u : Full T) (L : List Border) :
    ∃ l,Full (l.reverse++T) ∧ SamePrefixes T L l := by
  induction L generalizing T with
  | nil => exact ⟨[],u,fun n => ⟨n,fun _ _ => Iff.rfl⟩⟩
  | cons e L ih =>
    by_cases w : ∃ G : Paint,Silent G T ∧ e.read G=true
    · obtain ⟨G,x,y⟩ := w
      obtain ⟨l,p,h⟩ := ih (new_bit u x y)
      refine ⟨e::l,by simpa using p,?_⟩
      intro n
      cases n with
      | zero => exact ⟨0,fun _ _ => Iff.rfl⟩
      | succ n =>
        obtain ⟨k,a⟩ := h n
        refine ⟨k+1,?_⟩
        intro F f
        rw [List.take_succ_cons,List.take_succ_cons,on_more,on_more]
        by_cases v : e.read F=false
        · rw [a F (on_more.mpr ⟨v,f⟩)]
        simp [v]
    obtain ⟨l,p,h⟩ := ih u
    refine ⟨l,p,?_⟩
    intro n
    cases n with
    | zero => exact ⟨0,fun _ _ => Iff.rfl⟩
    | succ n =>
      obtain ⟨k,a⟩ := h n
      refine ⟨k,?_⟩
      intro F f
      have v := Bool.eq_false_iff.mpr (fun r => w ⟨F,f,r⟩)
      simp only [List.take_succ_cons,on_more,v,true_and,a F f]

theorem quiet_end (u : Full l.reverse) (h : 5≤l.length) (r : Silent F l) :
    Constant F := by
  apply constant_on Faces.spanning
  intro e _
  apply Bool.eq_false_iff.mpr
  intro a
  have q := dimension (new_bit u (by simpa [Silent] using r) a)
  simp at q
  omega

theorem trim (L : List Border) : ∃ l : List Border,Full l.reverse ∧
    ∀ n,∃ k,∀ F : Paint,Silent F (L.take n) ↔ Silent F (l.take k) := by
  obtain ⟨l,p,h⟩ := trim_aux full_empty L
  refine ⟨l,by simpa using p,?_⟩
  intro n
  obtain ⟨k,a⟩ := h n
  exact ⟨k,fun F => a F (by simp [Silent])⟩

end Xinghan.Marked.Listen.Hear.Census
