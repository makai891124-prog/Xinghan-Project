import FifteenPriorTree

/-!
代入一棵真实的见亮策略。剪掉全灭路径上必灭的问题，得到五条边顺次试、见亮即停的方案，对每个输入都不比原策略慢。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}

def Blank (d : Table) (qs : List State) :=
  ∀ q∈qs,lamp q (save d)=false

theorem off (p : (track s).map shape=l.map label) (a : Shows F (save d)) (n : Nat) :
    true∉(execute d s).take n ↔ Silent F (l.take n) := by
  have h : ((track s).take n).map shape=(l.take n).map label := by
    rw [List.map_take,List.map_take,p]
  have z : true∉(execute d s).take n ↔ Blank d (((track s).take n).map shape) := by
    simp [Blank,hit_by,actual,-List.map_take]
  rw [z,h]
  simp only [Blank,List.forall_mem_map,edge_read _ a,Silent]

theorem connected_on_dark (w : Wins s) (p : (track s).map shape=l.map label) :
    Connected l := by
  apply join_all
  intro F v
  apply Classical.byContradiction
  intro u
  obtain ⟨x,k⟩ := (detected _).mpr u
  have a : Shows F (save (fill x)) := by rwa [saved]
  have z := w (fill x) a.1
  let n := (execute (fill x) s).length
  have h := (off p a n).mpr (fun e m => v _ (List.mem_of_mem_take m))
  rw [show n=(execute (fill x) s).length by rfl,List.take_length] at h
  exact h z

theorem all_one (l : List Border) : ∀ p∈Faces.along l,fee p=1 := by
  intro p k
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp k
  exact (face_question _).1

def halt (l : List Border) := stopAt (Faces.along l)

theorem wins_halt (h : Connected l) : Wins (halt l) := by
  rw [wins,halt,history]
  exact (hits _).mpr h

theorem at_most (w : Wins s) (p : (track s).map shape=L.map label)
    (h : ∀ (F : Paint) (n : Nat),Silent F (l.take n) → Silent F (L.take n))
    (u : Second d) :
    (execute d (halt l)).length≤(execute d s).length := by
  let n := (execute d s).length
  have a : (track (halt l)).map shape=l.map label := by rw [halt,history,real_sequence]
  apply instant
  apply Classical.byContradiction
  intro j
  have t := (off a (displays u) n).mp j
  have b := (off p (displays u) n).mpr (h _ _ t)
  rw [show n=(execute d s).length by rfl,List.take_length] at b
  exact b (w _ u)

theorem speedup (i : Single s) (w : Wins s) :
    ∃ l : List Border,l.length=5 ∧ Connected l ∧ Single (halt l) ∧ Wins (halt l) ∧
      ∀ d,Second d → (execute d (halt l)).length≤(execute d s).length := by
  obtain ⟨L,p⟩ := sequence _ (track_one i)
  obtain ⟨l,_,u,t,h⟩ := shrink (connected_on_dark w p)
  exact ⟨l,u,t,one_per_stop (all_one _),wins_halt t,fun _ a => at_most w p h a⟩

end Xinghan.Marked.Listen.Hear.Prior
