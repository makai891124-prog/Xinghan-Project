import FifteenCensusSheet

/-!
每轮只要知道开头四次各有多少人尚未见亮。总人数在所有轮次中共用。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def short (P : List (List Border)) := ∀ l∈P,Prior.Full l.reverse

theorem shortened (P : List (List Border)) : ∃ R : List (List Border),
    R.length=P.length ∧ short R ∧
    ∀ d X Y, Agree d R X Y → Agree d P X Y := by
  induction P with
  | nil => exact ⟨[],rfl,by simp [short],fun _ _ _ t => t⟩
  | cons L P ih =>
    obtain ⟨R,r,s,t⟩ := ih
    obtain ⟨l,u,f⟩ := trim L
    refine ⟨l::R,by simp [r],by simpa [short,u] using s,?_⟩
    intro d X Y h
    refine ⟨h.1,?_⟩
    rw [List.forall_mem_cons]
    have v : Agree d R X Y := ⟨h.1,fun i p => h.2 i (List.mem_cons_of_mem _ p)⟩
    refine ⟨?_,(t _ _ _ v).2⟩
    intro n
    obtain ⟨k,a⟩ := f n
    have g : dark (L.take n)=dark (l.take k) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [dark_iff,dark_iff,a]
    unfold left
    rw [g]
    exact h.2 _ List.mem_cons_self k

def panel (P : List (List Border)) : List (List Border) :=
  P.flatMap fun l => [l.take 1,l.take 2,l.take 3,l.take 4]

def rows (P : List (List Border)) := [] :: panel P

def same (d : Nat) (L : List (List Border)) (X Y : Crowd) :=
  ∀ t∈L,left X t%d=left Y t%d

theorem row_size (P : List (List Border)) : (rows P).length=1+4*P.length := by
  have s : (panel P).length=4*P.length := by
    induction P with
    | nil => rfl
    | cons l P ih =>
      simp only [panel,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
      omega
  rw [rows,List.length_cons,s,Nat.add_comm]

theorem part (u : Agree d P X Y) : same d (rows P) X Y := by
  intro L h
  rcases List.mem_cons.mp h with rfl | t
  · exact u.1
  obtain ⟨l,a,x⟩ := List.mem_flatMap.mp t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at x
  rcases x with rfl|rfl|rfl|rfl <;> exact u.2 l a _

theorem outline (q : short P) (h : same d (rows P) X Y) : Agree d P X Y := by
  have s := h _ List.mem_cons_self
  refine ⟨s,?_⟩
  intro l a n
  have r : ∀ u∈[l.take 1,l.take 2,l.take 3,l.take 4],left X u%d=left Y u%d :=
    fun u y => h _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,a,y⟩))
  simp at r
  by_cases t : n≤4
  · have v : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases v with rfl|rfl|rfl|rfl|rfl
    · simpa using s
    · exact r.1
    · exact r.2.1
    · exact r.2.2.1
    exact r.2.2.2
  by_cases z : l.length≤4
  · rw [List.take_of_length_le (by omega : l.length≤n),← List.take_of_length_le z]
    exact r.2.2.2
  have f := empty_at_five (q _ a) (by omega : 5≤n) (by omega)
  rw [f,f]

end Xinghan.Marked.Listen.Hear.Census
