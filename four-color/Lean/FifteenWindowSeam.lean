import FifteenWindowDrift

/-!
精确递推。某一前段连同交界轮必须能单独确定静态解释，从该交界轮本身重新开始，剩下的轮表还要能应付少一段的变化。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

theorem next_cut (a : ¬Loose d X (P++[e])) (h : Safe d X k (e::S)) :
    Safe d X (k+1) (P++e::S) := by
  rintro ⟨L,R,g,b,c⟩
  rcases List.append_eq_append_iff.mp g with ⟨T,rfl,m⟩|⟨T,rfl,rfl⟩
  · cases T with
    | nil => simp at m; exact h (m.symm ▸ c)
    | cons t T =>
      have r : e=t := (List.cons.inj m).1
      subst t
      apply a
      apply shorter b
      intro f k
      simp at k ⊢
      grind
  exact h (later c)

theorem earliest (h : ¬Loose d X L) :
    ∃ P e S,L=P++e::S ∧ Loose d X P ∧ ¬Loose d X (P++[e]) := by
  have aux (S P : Schedule) (a : Loose d X P) (v : ¬Loose d X (P++S)) :
      ∃ T e R,P++S=T++e::R ∧ Loose d X T ∧ ¬Loose d X (T++[e]) := by
    induction S generalizing P with
    | nil => exact (v (by simpa using a)).elim
    | cons e S ih =>
      by_cases q : Loose d X (P++[e])
      · obtain ⟨T,t,R,z⟩ := ih (P++[e]) q (by simpa using v)
        exact ⟨T,t,R,by simpa using z⟩
      exact ⟨P,e,S,rfl,a,q⟩
  exact aux L [] (.inl rfl) h

theorem must_cut (h : Safe d X (k+1) L) :
    ∃ P e S,L=P++e::S ∧ Pins d X (P++[e]) ∧ Safe d X k (e::S) := by
  obtain ⟨P,e,S,g,a,b⟩ := earliest (last h)
  exact ⟨P,e,S,g,(tight b).2,fun t => h ⟨P,_,g,a,t⟩⟩

theorem seam : Safe d X (k+1) L ↔
    ∃ P e S,L=P++e::S ∧ Pins d X (P++[e]) ∧ Safe d X k (e::S) := by
  refine ⟨must_cut,?_⟩
  rintro ⟨P,e,S,rfl,g,a⟩
  exact next_cut (lock (by simp) g) a

end Xinghan.Marked.Listen.Hear.Census.Window
